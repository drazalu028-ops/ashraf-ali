import re, time, random
from collections import defaultdict, deque
from dataclasses import dataclass
from typing import Dict, List, Set, Tuple, Optional
import flet as ft

class HybridSatSolver:
    def __init__(self): self.num_vars, self.clauses = 0, []
    def new_var(self) -> int: self.num_vars += 1; return self.num_vars
    def add_clause(self, lits: List[int]):
        s = set(lits)
        if not any(-l in s for l in s): self.clauses.append(list(s))
    def encode_and(self, a: int, b: int, o: int): self.add_clause([-a,-b,o]); self.add_clause([a,-o]); self.add_clause([b,-o])
    def encode_or(self, a: int, b: int, o: int): self.add_clause([a,b,-o]); self.add_clause([-a,o]); self.add_clause([-b,o])
    def encode_not(self, a: int, o: int): self.add_clause([-a,-o]); self.add_clause([a,o])
    def encode_xor(self, a: int, b: int, o: int): self.add_clause([-a,-b,-o]); self.add_clause([a,b,-o]); self.add_clause([a,-b,o]); self.add_clause([-a,b,o])
    def solve(self, timeout_sec: float = 4.0) -> Tuple[str, Optional[Dict[int, bool]]]:
        if any(len(c) == 0 for c in self.clauses): return ("UNSAT", None)
        t0, nv, cls = time.perf_counter(), self.num_vars, [list(c) for c in self.clauses]
        def up(assign: Dict[int, bool]):
            cur, chg = dict(assign), True
            while chg:
                if time.perf_counter() - t0 > timeout_sec: return ("TIMEOUT", None)
                chg = False
                for cl in cls:
                    un, sf = [], False
                    for l in cl:
                        v = abs(l)
                        if v in cur:
                            if (cur[v] if l > 0 else not cur[v]): sf = True; break
                        else: un.append(l)
                    if sf: continue
                    if not un: return ("UNSAT", None)
                    if len(un) == 1: cur[abs(un[0])] = (un[0] > 0); chg = True
            return ("OK", cur)
        def dpll(assign: Dict[int, bool]):
            if time.perf_counter() - t0 > timeout_sec: return ("TIMEOUT", None)
            st, pr = up(assign)
            if st != "OK" or pr is None: return (st, None)
            if len(pr) == nv: return ("SAT", pr)
            bv = next((v for v in range(1, nv + 1) if v not in pr), None)
            if bv is None: return ("SAT", pr)
            for val in (True, False):
                nx = dict(pr); nx[bv] = val; s2, r2 = dpll(nx)
                if s2 in ("SAT", "TIMEOUT"): return (s2, r2)
            return ("UNSAT", None)
        return dpll({})

GATES = {"AND", "OR", "NOT", "NAND", "NOR", "XOR", "XNOR", "BUF", "DFF"}

@dataclass
class GateNode:
    name: str; gate_type: str; inputs: List[str]; output: str

class UnifiedCircuit:
    def __init__(self, name: str):
        self.name, self.primary_inputs, self.primary_outputs = name, [], []
        self.gates, self.wires, self.dffs, self.comb_order = {}, set(), [], []
    def add_pi(self, w: str):
        if w not in self.primary_inputs: self.primary_inputs.append(w); self.wires.add(w)
    def add_po(self, w: str):
        if w not in self.primary_outputs: self.primary_outputs.append(w); self.wires.add(w)
    def add_gate(self, name: str, gt: str, inps: List[str], out: str):
        gt = gt.upper(); assert gt in GATES and out not in self.gates, f"Invalid: {out}"
        n = GateNode(name, gt, list(inps), out); self.gates[out] = n; self.wires.add(out)
        for i in inps: self.wires.add(i)
        if gt == "DFF": self.dffs.append(n)
    def compile(self):
        for w in self.wires: assert w in self.primary_inputs or w in self.gates, f"Floating: {w}"
        ind, adj, comb = {}, defaultdict(list), [g for g in self.gates.values() if g.gate_type != "DFF"]
        for g in comb:
            ind[g.output] = sum(1 for i in g.inputs if i in self.gates and self.gates[i].gate_type != "DFF")
            for i in g.inputs:
                if i in self.gates and self.gates[i].gate_type != "DFF": adj[i].append(g.output)
        q, ord_g = deque([o for o, d in ind.items() if d == 0]), []
        while q:
            c = q.popleft(); ord_g.append(self.gates[c])
            for nx in adj[c]:
                ind[nx] -= 1
                if ind[nx] == 0: q.append(nx)
        assert len(ord_g) == len(comb), "Combinational loop!"; self.comb_order = ord_g
    def coi(self, targets: List[str]) -> Set[str]:
        vis, q = set(targets), deque(targets)
        while q:
            w = q.popleft()
            if w in self.gates:
                for i in self.gates[w].inputs:
                    if i not in vis: vis.add(i); q.append(i)
        return vis
    def crit_path(self) -> int:
        d = {w: 0 for w in self.wires}
        for g in self.comb_order: d[g.output] = max((d[i] for i in g.inputs), default=-1) + 1
        return max(d.values(), default=0)
    @staticmethod
    def from_bench(code: str) -> "UnifiedCircuit":
        ckt, idx = UnifiedCircuit("DUT"), 0
        for raw in code.splitlines():
            ln = raw.split("#")[0].strip()
            if not ln: continue
            up = ln.upper()
            if up.startswith("INPUT(") and ln.endswith(")"): ckt.add_pi(ln[6:-1].strip())
            elif up.startswith("OUTPUT(") and ln.endswith(")"): ckt.add_po(ln[7:-1].strip())
            elif "=" in ln:
                lhs, rhs = ln.split("=", 1); po, pc = rhs.find("("), rhs.rfind(")")
                assert po != -1 and pc != -1, f"Syntax: {ln}"; idx += 1
                ckt.add_gate(f"G{idx}", rhs[:po].strip(), [x.strip() for x in rhs[po+1:pc].split(",") if x.strip()], lhs.strip())
        assert ckt.gates; ckt.compile(); return ckt
    @staticmethod
    def from_verilog(code: str) -> "UnifiedCircuit":
        cln = re.sub(r"//.*", "", re.sub(r"/\*.*?\*/", "", code, flags=re.S))
        ckt, idx, aux, clks = UnifiedCircuit("DUT"), 0, 0, {"clk", "clock", "CLK", "CLOCK"}
        def exp(b: str) -> List[str]:
            b = re.sub(r"\b(?:input|output|wire|reg)\b", "", b).strip()
            vm = re.match(r"^\[\s*(\d+)\s*:\s*(\d+)\s*\]\s*(.+)$", b)
            rn = [x.strip() for x in (vm.group(3) if vm else b).split(",") if x.strip()]
            if not vm: return rn
            m, l = int(vm.group(1)), int(vm.group(2)); st = -1 if m >= l else 1
            return [f"{r}_{k}" for r in rn for k in range(m, l + st, st)]
        def ns(t: str) -> str:
            m = re.match(r"^([A-Za-z_]\w*)\s*\[\s*(\d+)\s*\]$", t.strip())
            return f"{m.group(1)}_{m.group(2)}" if m else t.strip()
        ap = re.compile(r"always\s*@\s*\(\s*posedge\s+([A-Za-z_]\w*)\s*\)\s*(?:begin\s*(.*?)\s*end|([^;]+;))", flags=re.S)
        for m in ap.finditer(cln):
            clks.add(m.group(1))
            for st in (m.group(2) if m.group(2) is not None else m.group(3)).split(";"):
                if st.strip():
                    l, r = st.strip().split("<=" if "<=" in st else "=", 1); idx += 1
                    ckt.add_gate(f"DFF_{idx}", "DFF", [ns(r)], ns(l))
        mod_m = re.search(r"module\s+[A-Za-z_]\w*\s*\((.*?)\)\s*;", cln, flags=re.S)
        if mod_m:
            for port in mod_m.group(1).split(","):
                p = port.strip()
                if p.startswith("input "):
                    for s in exp(p):
                        if s not in clks: ckt.add_pi(s)
                elif p.startswith("output "):
                    for s in exp(p): ckt.add_po(s)
        for raw in ap.sub("", cln).split(";"):
            st = " ".join(raw.strip().split())
            if not st or st.startswith(("module ", "wire ", "reg ")) or st == "endmodule": continue
            if st.startswith("input "):
                for s in exp(st):
                    if s not in clks: ckt.add_pi(s)
            elif st.startswith("output "):
                for s in exp(st): ckt.add_po(s)
            elif st.startswith("assign "):
                l, r = st[7:].strip().split("=", 1); ow, r, inv = ns(l), r.strip(), False
                if r.startswith("~(") and r.endswith(")"): inv, r = True, r[2:-1].strip()
                elif r.startswith("(") and r.endswith(")"): r = r[1:-1].strip()
                om = {"&": "AND", "|": "OR", "^": "XOR"}; fo = next((o for o in om if o in r), None)
                if not fo:
                    idx += 1; ckt.add_gate(f"G{idx}", "NOT" if r.startswith("~") else "BUF", [ns(r[1:] if r.startswith("~") else r)], ow)
                else:
                    ri = []
                    for p in [x.strip() for x in r.split(fo) if x.strip()]:
                        if p.startswith("~"):
                            aux += 1; iw = f"_inv_{aux}"; idx += 1; ckt.add_gate(f"G{idx}", "NOT", [ns(p[1:])], iw); ri.append(iw)
                        else: ri.append(ns(p))
                    gt = {"AND": "NAND", "OR": "NOR", "XOR": "XNOR"}[om[fo]] if inv else om[fo]; idx += 1
                    ckt.add_gate(f"G{idx}", gt, ri, ow)
            else:
                gm = re.match(r"^(and|or|not|nand|nor|xor|xnor|buf)\s*(?:[A-Za-z_]\w*)?\s*\((.+)\)$", st, flags=re.I)
                assert gm, f"Unsupported: {st}"; ps = [ns(p) for p in gm.group(2).split(",") if p.strip()]; idx += 1
                ckt.add_gate(f"G{idx}", gm.group(1), ps[1:], ps[0])
        assert ckt.gates; ckt.compile(); return ckt

def simulate(ckt: UnifiedCircuit, seq: List[Dict[str, int]]) -> List[Dict[str, int]]:
    st, tr = {d.output: 0 for d in ckt.dffs}, []
    for pv in seq:
        wv = {pi: int(pv.get(pi, 0) & 1) for pi in ckt.primary_inputs}
        for d in ckt.dffs: wv[d.output] = st[d.output]
        for g in ckt.comb_order:
            iv, gt = [wv[i] for i in g.inputs], g.gate_type
            wv[g.output] = iv[0] if gt=="BUF" else (1-iv[0] if gt=="NOT" else (int(all(v==1 for v in iv)) if gt=="AND" else (1-int(all(v==1 for v in iv)) if gt=="NAND" else (int(any(v==1 for v in iv)) if gt=="OR" else (1-int(any(v==1 for v in iv)) if gt=="NOR" else (sum(iv)%2 if gt=="XOR" else 1-(sum(iv)%2)))))))
        st = {d.output: wv[d.inputs[0]] for d in ckt.dffs}; tr.append(wv)
    return tr

def run_audit(code: str, ext: str, tw: str) -> str:
    t0 = time.perf_counter()
    ckt = UnifiedCircuit.from_verilog(code) if ext == ".v" else UnifiedCircuit.from_bench(code)
    rng = random.Random(2026)
    tr = simulate(ckt, [{pi: rng.randint(0, 1) for pi in ckt.primary_inputs} for _ in range(1000)])
    cp = ckt.coi(ckt.primary_outputs); sh = sorted(list(ckt.wires - cp)); an = []
    for w in sorted(ckt.wires):
        if w in ckt.primary_inputs: continue
        p1 = sum(s[w] for s in tr) / len(tr); act = min(p1, 1.0 - p1)
        if act <= 0.015 or w in sh: an.append(f"• {w}: {'SHADOW_TROJAN' if w in sh else 'RARE_TRIGGER'} (Act={round(act,4)})")
    bw = tw.strip() or (ckt.primary_outputs[0] if ckt.primary_outputs else ""); fs = "SAFE (15 Cycles)"
    if bw in ckt.wires:
        aw = ckt.coi([bw])
        for k in range(1, 16):
            sat, tv = HybridSatSolver(), []
            for t in range(k):
                wv = {pi: sat.new_var() for pi in ckt.primary_inputs if pi in aw}
                for d in ckt.dffs:
                    if d.output in aw:
                        if t == 0: q0 = sat.new_var(); sat.add_clause([-q0]); wv[d.output] = q0
                        else: wv[d.output] = tv[t-1][d.inputs[0]]
                for g in ckt.comb_order:
                    if g.output in aw:
                        iv, gt = [wv[i] for i in g.inputs], g.gate_type
                        if gt == "BUF": wv[g.output] = iv[0]
                        elif gt == "NOT": o = sat.new_var(); sat.encode_not(iv[0], o); wv[g.output] = o
                        else:
                            acc, bp = iv[0], {"AND":"AND","NAND":"AND","OR":"OR","NOR":"OR","XOR":"XOR","XNOR":"XOR"}[gt]
                            for nx in iv[1:]:
                                tm = sat.new_var()
                                if bp == "AND": sat.encode_and(acc, nx, tm)
                                elif bp == "OR": sat.encode_or(acc, nx, tm)
                                else: sat.encode_xor(acc, nx, tm)
                                acc = tm
                            if gt in ("NAND","NOR","XNOR"): iv2 = sat.new_var(); sat.encode_not(acc, iv2); wv[g.output] = iv2
                            else: wv[g.output] = acc
                tv.append(wv)
            sat.add_clause([tv[k-1][bw]]); st, mod = sat.solve(1.0)
            if st == "SAT" and mod: fs = f"BUG PROVEN in {k} cycles on '{bw}'!"; break
    res = [f"✅ Done in {round(time.perf_counter()-t0,3)}s", f"📊 {len(ckt.gates)} Gates | {len(ckt.wires)} Wires | Depth: {ckt.crit_path()}", f"🔍 Formal ({bw}): {fs}", f"🛡️ Trojan: {'⚠️ RISK' if (sh or an) else '✅ CLEAN'}"]
    if sh: res.append(f"   Shadow: {', '.join(sh)}")
    res.extend(an); return "\n".join(res)

DEF_V = """module secure_fsm_trojan (input clk, input en, input trigger_a, input trigger_b, output alarm_out, output status_ok);
    wire q0_nxt, q1_nxt, q2_nxt, q0, q1, q2, c1, c2, trojan_arm, trojan_fire, not_q1, shadow_dead;
    assign q0_nxt = q0 ^ en; always @(posedge clk) q0 <= q0_nxt;
    and g1 (c1, q0, en); assign q1_nxt = q1 ^ c1; always @(posedge clk) q1 <= q1_nxt;
    and g2 (c2, q1, c1); assign q2_nxt = q2 ^ c2; always @(posedge clk) q2 <= q2_nxt;
    not g3 (not_q1, q1); and g4 (trojan_arm, q2, not_q1, q0); and g5 (trojan_fire, trigger_a, trigger_b);
    and g6 (alarm_out, trojan_arm, trojan_fire); xor g7 (shadow_dead, trigger_a, q0); not g8 (status_ok, alarm_out);
endmodule"""

def main(page: ft.Page):
    page.title = "Anyms EDA Studio Pro"; page.theme_mode = ft.ThemeMode.DARK; page.scroll = ft.ScrollMode.ADAPTIVE; page.padding = 16
    ext = ft.Dropdown(label="Format", value=".v", options=[ft.dropdown.Option(".v"), ft.dropdown.Option(".bench")], width=110)
    tw = ft.TextField(label="Target Wire", expand=True)
    cd = ft.TextField(label="Circuit Code", value=DEF_V, multiline=True, min_lines=8, max_lines=14, text_size=12)
    out = ft.Text(value="Ready...", selectable=True, size=14)
    def run(e):
        out.value = "⏳ Running..."; page.update()
        try: out.value = run_audit(cd.value, ext.value, tw.value)
        except Exception as ex: out.value = f"❌ Error: {ex}"
        page.update()
    page.add(ft.Text("🛡️ Anyms EDA Studio Pro", size=22, weight=ft.FontWeight.BOLD, color=ft.Colors.CYAN_400), ft.Row([ext, tw]), cd, ft.ElevatedButton("🚀 Run Audit", on_click=run, width=400, height=48, bgcolor=ft.Colors.CYAN_700, color=ft.Colors.WHITE), ft.Container(content=out, padding=12, bgcolor=ft.Colors.BLUE_GREY_900, border_radius=8))

ft.app(target=main)
