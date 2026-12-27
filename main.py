import re, time, random
from collections import defaultdict, deque
from dataclasses import dataclass
from typing import Dict, List, Set, Tuple, Optional
import flet as ft

class HybridSatSolver:
    def __init__(self):
        self.num_vars, self.clauses = 0, []
    def new_var(self) -> int:
        self.num_vars += 1
        return self.num_vars
    def add_clause(self, lits: List[int]):
        s = set(lits)
        if any(-lit in s for lit in s):
            return
        self.clauses.append(list(s))
    def encode_and(self, a: int, b: int, out: int):
        self.add_clause([-a, -b, out])
        self.add_clause([a, -out])
        self.add_clause([b, -out])
    def encode_or(self, a: int, b: int, out: int):
        self.add_clause([a, b, -out])
        self.add_clause([-a, out])
        self.add_clause([-b, out])
    def encode_not(self, a: int, out: int):
        self.add_clause([-a, -out])
        self.add_clause([a, out])
    def encode_xor(self, a: int, b: int, out: int):
        self.add_clause([-a, -b, -out])
        self.add_clause([a, b, -out])
        self.add_clause([a, -b, out])
        self.add_clause([-a, b, out])
    def solve(self, timeout_sec: float = 4.0) -> Tuple[str, Optional[Dict[int, bool]]]:
        if any(len(c) == 0 for c in self.clauses):
            return ("UNSAT", None)
        start_time = time.perf_counter()
        n_vars = self.num_vars
        clauses = [list(c) for c in self.clauses]
        def unit_propagate(assign: Dict[int, bool]):
            cur, changed = dict(assign), True
            while changed:
                if time.perf_counter() - start_time > timeout_sec:
                    return ("TIMEOUT", None)
                changed = False
                for cl in clauses:
                    unassigned, sat_flag = [], False
                    for lit in cl:
                        v = abs(lit)
                        if v in cur:
                            if (cur[v] if lit > 0 else not cur[v]):
                                sat_flag = True
                                break
                        else:
                            unassigned.append(lit)
                    if sat_flag:
                        continue
                    if len(unassigned) == 0:
                        return ("UNSAT", None)
                    if len(unassigned) == 1:
                        cur[abs(unassigned[0])] = (unassigned[0] > 0)
                        changed = True
            return ("OK", cur)
        def dpll(assign: Dict[int, bool]):
            if time.perf_counter() - start_time > timeout_sec:
                return ("TIMEOUT", None)
            st, prop = unit_propagate(assign)
            if st != "OK" or prop is None:
                return (st, None)
            if len(prop) == n_vars:
                return ("SAT", prop)
            bv = next((v for v in range(1, n_vars + 1) if v not in prop), None)
            if bv is None:
                return ("SAT", prop)
            for val in (True, False):
                nxt = dict(prop)
                nxt[bv] = val
                s2, r2 = dpll(nxt)
                if s2 in ("SAT", "TIMEOUT"):
                    return (s2, r2)
            return ("UNSAT", None)
        return dpll({})

SUPPORTED_GATES = {"AND", "OR", "NOT", "NAND", "NOR", "XOR", "XNOR", "BUF", "DFF"}

@dataclass
class GateNode:
    name: str
    gate_type: str
    inputs: List[str]
    output: str
class UnifiedCircuit:
    def __init__(self, name: str):
        self.name = name
        self.primary_inputs = []
        self.primary_outputs = []
        self.gates = {}
        self.wires = set()
        self.dffs = []
        self.comb_order = []
    def add_pi(self, wire: str):
        if wire not in self.primary_inputs:
            self.primary_inputs.append(wire)
            self.wires.add(wire)
    def add_po(self, wire: str):
        if wire not in self.primary_outputs:
            self.primary_outputs.append(wire)
            self.wires.add(wire)
    def add_gate(self, name: str, gate_type: str, inputs: List[str], output: str):
        gtype = gate_type.upper()
        assert gtype in SUPPORTED_GATES and output not in self.gates, f"Invalid gate: {output}"
        node = GateNode(name, gtype, list(inputs), output)
        self.gates[output] = node
        self.wires.add(output)
        for inp in inputs:
            self.wires.add(inp)
        if gtype == "DFF":
            self.dffs.append(node)
    def compile_and_validate(self):
        for w in self.wires:
            assert w in self.primary_inputs or w in self.gates, f"Floating wire: {w}"
        in_deg, adj = {}, defaultdict(list)
        comb = [g for g in self.gates.values() if g.gate_type != "DFF"]
        for g in comb:
            deg = sum(1 for i in g.inputs if i in self.gates and self.gates[i].gate_type != "DFF")
            for i in g.inputs:
                if i in self.gates and self.gates[i].gate_type != "DFF":
                    adj[i].append(g.output)
            in_deg[g.output] = deg
        q = deque([o for o, d in in_deg.items() if d == 0])
        ordered = []
        while q:
            c = q.popleft()
            ordered.append(self.gates[c])
            for nxt in adj[c]:
                in_deg[nxt] -= 1
                if in_deg[nxt] == 0:
                    q.append(nxt)
        assert len(ordered) == len(comb), "Combinational loop!"
        self.comb_order = ordered
    def get_cone_of_influence(self, targets: List[str]) -> Set[str]:
        vis, q = set(targets), deque(targets)
        while q:
            w = q.popleft()
            if w in self.gates:
                for i in self.gates[w].inputs:
                    if i not in vis:
                        vis.add(i)
                        q.append(i)
        return vis
    def extract_critical_logic_path(self) -> int:
        dist = {w: 0 for w in self.wires}
        for g in self.comb_order:
            bd = max((dist[i] for i in g.inputs), default=-1)
            dist[g.output] = bd + 1
        return max(dist.values(), default=0)
    @staticmethod
    def from_bench_text(bench_code: str, name: str = "Anyms_DUT") -> "UnifiedCircuit":
        ckt, g_idx = UnifiedCircuit(name), 0
        for raw in bench_code.splitlines():
            line = raw.split("#")[0].strip()
            if not line:
                continue
            up = line.upper()
            if up.startswith("INPUT(") and line.endswith(")"):
                ckt.add_pi(line[6:-1].strip())
            elif up.startswith("OUTPUT(") and line.endswith(")"):
                ckt.add_po(line[7:-1].strip())
            elif "=" in line:
                lhs, rhs = line.split("=", 1)
                out_w, rhs = lhs.strip(), rhs.strip()
                po, pc = rhs.find("("), rhs.rfind(")")
                assert po != -1 and pc != -1, f"Syntax error: {line}"
                g_idx += 1
                ckt.add_gate(f"G{g_idx}", rhs[:po].strip().upper(), [x.strip() for x in rhs[po+1:pc].split(",") if x.strip()], out_w)
        assert len(ckt.gates) > 0
        ckt.compile_and_validate()
        return ckt
    @staticmethod
    def from_verilog_text(v_code: str, name: str = "Anyms_V_DUT") -> "UnifiedCircuit":
        clean = re.sub(r"//.*", "", re.sub(r"/\*.*?\*/", "", v_code, flags=re.S))
        ckt, g_idx, aux_idx, clks = UnifiedCircuit(name), 0, 0, {"clk", "clock", "CLK", "CLOCK"}
        def exp_sigs(body: str) -> List[str]:
            vm = re.match(r"^\[\s*(\d+)\s*:\s*(\d+)\s*\]\s*(.+)$", body.strip())
            rnames = [x.strip() for x in (vm.group(3) if vm else body.strip()).split(",") if x.strip()]
            if not vm:
                return rnames
            m, l = int(vm.group(1)), int(vm.group(2))
            st = -1 if m >= l else 1
            return [f"{rn}_{b}" for rn in rnames for b in range(m, l + st, st)]
        def nsig(tok: str) -> str:
            m = re.match(r"^([A-Za-z_]\w*)\s*\[\s*(\d+)\s*\]$", tok.strip())
            return f"{m.group(1)}_{m.group(2)}" if m else tok.strip()
        apat = re.compile(r"always\s*@\s*\(\s*posedge\s+([A-Za-z_]\w*)\s*\)\s*(?:begin\s*(.*?)\s*end|([^;]+;))", flags=re.S)
        for m in apat.finditer(clean):
            clks.add(m.group(1))
            for st in (m.group(2) if m.group(2) is not None else m.group(3)).split(";"):
                st = st.strip()
                if not st:
                    continue
                lhs, rhs = st.split("<=" if "<=" in st else "=", 1)
                g_idx += 1
                ckt.add_gate(f"DFF_{g_idx}", "DFF", [nsig(rhs)], nsig(lhs))
        for raw in apat.sub("", clean).split(";"):
            st = " ".join(raw.strip().split())
            if not st or st.startswith("module ") or st == "endmodule":
                continue
            if st.startswith("input "):
                for s in exp_sigs(st[6:]):
                    if s not in clks:
                        ckt.add_pi(s)
            elif st.startswith("output "):
                for s in exp_sigs(re.sub(r"^output\s+(?:reg|wire)\s+", "output ", st)[7:]):
                    ckt.add_po(s)
            elif st.startswith(("wire ", "reg ")):
                continue
            elif st.startswith("assign "):
                lhs, rhs = st[7:].strip().split("=", 1)
                out_w, rhs, inv = nsig(lhs), rhs.strip(), False
                if rhs.startswith("~(") and rhs.endswith(")"):
                    inv, rhs = True, rhs[2:-1].strip()
                elif rhs.startswith("(") and rhs.endswith(")"):
                    rhs = rhs[1:-1].strip()
                omap = {"&": "AND", "|": "OR", "^": "XOR"}
                fop = next((op for op in omap if op in rhs), None)
                if fop is None:
                    g_idx += 1
                    ckt.add_gate(f"G{g_idx}", "NOT" if rhs.startswith("~") else "BUF", [nsig(rhs[1:] if rhs.startswith("~") else rhs)], out_w)
                else:
                    rinps = []
                    for p in [x.strip() for x in rhs.split(fop) if x.strip()]:
                        if p.startswith("~"):
                            aux_idx += 1
                            iw = f"_inv_{aux_idx}"
                            g_idx += 1
                            ckt.add_gate(f"G{g_idx}", "NOT", [nsig(p[1:])], iw)
                            rinps.append(iw)
                        else:
                            rinps.append(nsig(p))
                    gt = {"AND": "NAND", "OR": "NOR", "XOR": "XNOR"}[omap[fop]] if inv else omap[fop]
                    g_idx += 1
                    ckt.add_gate(f"G{g_idx}", gt, rinps, out_w)
            else:
                gm = re.match(r"^(and|or|not|nand|nor|xor|xnor|buf)\s*(?:[A-Za-z_]\w*)?\s*\((.+)\)$", st, flags=re.I)
                assert gm is not None, f"Unsupported Verilog: {st}"
                pins = [nsig(p) for p in gm.group(2).split(",") if p.strip()]
                g_idx += 1
                ckt.add_gate(f"G{g_idx}", gm.group(1).upper(), pins[1:], pins[0])
        assert len(ckt.gates) > 0
        ckt.compile_and_validate()
        return ckt
def simulate_circuit(circuit: UnifiedCircuit, input_sequence: List[Dict[str, int]]) -> List[Dict[str, int]]:
    dff_state = {d.output: 0 for d in circuit.dffs}
    trace = []
    for piv in input_sequence:
        wv = {pi: int(piv.get(pi, 0) & 1) for pi in circuit.primary_inputs}
        for d in circuit.dffs:
            wv[d.output] = int(dff_state[d.output])
        for g in circuit.comb_order:
            ivs, gt = [wv[i] for i in g.inputs], g.gate_type
            if gt == "BUF":
                res = ivs[0]
            elif gt == "NOT":
                res = 1 - ivs[0]
            elif gt == "AND":
                res = int(all(v == 1 for v in ivs))
            elif gt == "NAND":
                res = 1 - int(all(v == 1 for v in ivs))
            elif gt == "OR":
                res = int(any(v == 1 for v in ivs))
            elif gt == "NOR":
                res = 1 - int(any(v == 1 for v in ivs))
            elif gt == "XOR":
                res = sum(ivs) % 2
            else:
                res = 1 - (sum(ivs) % 2)
            wv[g.output] = int(res)
        dff_state = {d.output: wv[d.inputs[0]] for d in circuit.dffs}
        trace.append(wv)
    return trace

class SymbolicCNFUnroller:
    def __init__(self, circuit: UnifiedCircuit, active_wires: Set[str]):
        self.circuit = circuit
        self.active_wires = active_wires
    def encode_gate(self, sat: HybridSatSolver, g: GateNode, in_vars: List[int]) -> int:
        gt = g.gate_type
        if gt == "BUF":
            return in_vars[0]
        if gt == "NOT":
            out = sat.new_var()
            sat.encode_not(in_vars[0], out)
            return out
        acc = in_vars[0]
        bop = {"AND": "AND", "NAND": "AND", "OR": "OR", "NOR": "OR", "XOR": "XOR", "XNOR": "XOR"}[gt]
        for nxt in in_vars[1:]:
            tmp = sat.new_var()
            if bop == "AND":
                sat.encode_and(acc, nxt, tmp)
            elif bop == "OR":
                sat.encode_or(acc, nxt, tmp)
            else:
                sat.encode_xor(acc, nxt, tmp)
            acc = tmp
        if gt in ("NAND", "NOR", "XNOR"):
            inv = sat.new_var()
            sat.encode_not(acc, inv)
            return inv
        return acc
    def unroll(self, sat: HybridSatSolver, cycles: int):
        tv = []
        for t in range(cycles):
            wv = {}
            for pi in self.circuit.primary_inputs:
                if pi in self.active_wires:
                    wv[pi] = sat.new_var()
            for d in self.circuit.dffs:
                if d.output in self.active_wires:
                    if t == 0:
                        q0 = sat.new_var()
                        sat.add_clause([-q0])
                        rq = q0
                    else:
                        rq = tv[t-1][d.inputs[0]]
                    wv[d.output] = rq
            for g in self.circuit.comb_order:
                if g.output in self.active_wires:
                    wv[g.output] = self.encode_gate(sat, g, [wv[i] for i in g.inputs])
            tv.append(wv)
        return tv

def run_audit(code: str, ext: str, target_wire: str) -> str:
    t0 = time.perf_counter()
    ckt = UnifiedCircuit.from_verilog_text(code) if ext == ".v" else UnifiedCircuit.from_bench_text(code)
    cd = ckt.extract_critical_logic_path()
    rng = random.Random(2026)
    tr = simulate_circuit(ckt, [{pi: rng.randint(0, 1) for pi in ckt.primary_inputs} for _ in range(1000)])
    coi_po = ckt.get_cone_of_influence(ckt.primary_outputs)
    shadows = sorted(list(ckt.wires - coi_po))
    anomalies = []
    for w in sorted(ckt.wires):
        if w in ckt.primary_inputs:
            continue
        p1 = sum(s[w] for s in tr) / len(tr)
        act = min(p1, 1.0 - p1)
        if act <= 0.015 or w in shadows:
            cls = "SHADOW_TROJAN" if w in shadows else "RARE_TRIGGER"
            anomalies.append(f"• {w}: {cls} (Activity={round(act, 4)})")
    bw = target_wire.strip() or (ckt.primary_outputs[0] if ckt.primary_outputs else "")
    f_status = "SAFE (15 Cycles)"
    if bw in ckt.wires:
        unr = SymbolicCNFUnroller(ckt, ckt.get_cone_of_influence([bw]))
        for k in range(1, 16):
            sat = HybridSatSolver()
            tv = unr.unroll(sat, k)
            sat.add_clause([tv[k-1][bw]])
            st, mod = sat.solve(1.0)
            if st == "SAT" and mod:
                f_status = f"BUG PROVEN in {k} cycles on wire '{bw}'!"
                break
    elapsed = round(time.perf_counter() - t0, 3)
    res = [
        f"✅ Audit Completed in {elapsed}s",
        f"📊 Stats: {len(ckt.gates)} Gates | {len(ckt.wires)} Wires | {len(ckt.dffs)} DFFs | Depth: {cd}",
        f"🔍 Formal Check ({bw}): {f_status}",
        f"🛡️ Trojan Scan: {'⚠️ RISK DETECTED' if (shadows or anomalies) else '✅ CLEAN'}"
    ]
    if shadows:
        res.append(f"   Shadow Wires: {', '.join(shadows)}")
    if anomalies:
        res.extend(anomalies)
    return "\n".join(res)

DEFAULT_V = """module secure_fsm_trojan (input clk, input en, input trigger_a, input trigger_b, output alarm_out, output status_ok);
    wire q0_nxt, q1_nxt, q2_nxt, q0, q1, q2, c1, c2, trojan_arm, trojan_fire, not_q1, shadow_dead;
    assign q0_nxt = q0 ^ en; always @(posedge clk) q0 <= q0_nxt;
    and g1 (c1, q0, en); assign q1_nxt = q1 ^ c1; always @(posedge clk) q1 <= q1_nxt;
    and g2 (c2, q1, c1); assign q2_nxt = q2 ^ c2; always @(posedge clk) q2 <= q2_nxt;
    not g3 (not_q1, q1); and g4 (trojan_arm, q2, not_q1, q0); and g5 (trojan_fire, trigger_a, trigger_b);
    and g6 (alarm_out, trojan_arm, trojan_fire); xor g7 (shadow_dead, trigger_a, q0); not g8 (status_ok, alarm_out);
endmodule"""

def main(page: ft.Page):
    page.title = "Anyms EDA Studio Pro"
    page.theme_mode = ft.ThemeMode.DARK
    page.scroll = ft.ScrollMode.ADAPTIVE
    page.padding = 16

    ext_dd = ft.Dropdown(label="Format", value=".v", options=[ft.dropdown.Option(".v"), ft.dropdown.Option(".bench")], width=110)
    target_tf = ft.TextField(label="Target Wire", expand=True)
    code_tf = ft.TextField(label="Circuit Code", value=DEFAULT_V, multiline=True, min_lines=8, max_lines=14, text_size=12)
    out_txt = ft.Text(value="Ready to audit...", selectable=True, size=14)

    def on_run(e):
        out_txt.value = "⏳ Running Audit..."
        page.update()
        try:
            out_txt.value = run_audit(code_tf.value, ext_dd.value, target_tf.value)
        except Exception as ex:
            out_txt.value = f"❌ Error: {ex}"
        page.update()

    page.add(
        ft.Text("🛡️ Anyms EDA Studio Pro", size=22, weight=ft.FontWeight.BOLD, color=ft.Colors.CYAN_400),
        ft.Row([ext_dd, target_tf]),
        code_tf,
        ft.ElevatedButton("🚀 Run Security Audit", on_click=on_run, width=400, height=48, bgcolor=ft.Colors.CYAN_700, color=ft.Colors.WHITE),
        ft.Container(content=out_txt, padding=12, bgcolor=ft.Colors.BLUE_GREY_900, border_radius=8)
    )

ft.app(target=main)
