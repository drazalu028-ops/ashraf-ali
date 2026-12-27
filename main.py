
import re, time, random
from collections import defaultdict, deque
from dataclasses import dataclass
from typing import Dict, List, Set, Tuple, Optional
import flet as ft

class HybridSatSolver:
    def __init__(self):
        self.num_vars, self.clauses = 0, []
    def new_var(self) -> int:
        self.num_vars += 1; return self.num_vars
    def add_clause(self, lits: List[int]):
        s = set(lits)
        if any(-lit in s for lit in s): return
        self.clauses.append(list(s))
    def encode_and(self, a: int, b: int, out: int):
        self.add_clause([-a, -b, out]); self.add_clause([a, -out]); self.add_clause([b, -out])
    def encode_or(self, a: int, b: int, out: int):
        self.add_clause([a, b, -out]); self.add_clause([-a, out]); self.add_clause([-b, out])
    def encode_not(self, a: int, out: int):
        self.add_clause([-a, -out]); self.add_clause([a, out])
    def encode_xor(self, a: int, b: int, out: int):
        self.add_clause([-a, -b, -out]); self.add_clause([a, b, -out]); self.add_clause([a, -b, out]); self.add_clause([-a, b, out])
    def solve(self, timeout_sec: float = 4.0) -> Tuple[str, Optional[Dict[int, bool]]]:
        if any(len(c) == 0 for c in self.clauses): return ("UNSAT", None)
        start_time, n_vars, clauses = time.perf_counter(), self.num_vars, [list(c) for c in self.clauses]
        def unit_propagate(assign: Dict[int, bool]):
            cur, changed = dict(assign), True
            while changed:
                if time.perf_counter() - start_time > timeout_sec: return ("TIMEOUT", None)
                changed = False
                for cl in clauses:
                    unassigned, sat_flag = [], False
                    for lit in cl:
                        v = abs(lit)
                        if v in cur:
                            if (cur[v] if lit > 0 else not cur[v]): sat_flag = True; break
                        else: unassigned.append(lit)
                    if sat_flag: continue
                    if len(unassigned) == 0: return ("UNSAT", None)
                    if len(unassigned) == 1: cur[abs(unassigned[0])] = (unassigned[0] > 0); changed = True
            return ("OK", cur)
        def dpll(assign: Dict[int, bool]):
            if time.perf_counter() - start_time > timeout_sec: return ("TIMEOUT", None)
            st, prop = unit_propagate(assign)
            if st != "OK" or prop is None: return (st, None)
            if len(prop) == n_vars: return ("SAT", prop)
            bv = next((v for v in range(1, n_vars + 1) if v not in prop), None)
            if bv is None: return ("SAT", prop)
            for val in (True, False):
                nxt = dict(prop); nxt[bv] = val; s2, r2 = dpll(nxt)
                if s2 in ("SAT", "TIMEOUT"): return (s2, r2)
            return ("UNSAT", None)
        return dpll({})

SUPPORTED_GATES = {"AND", "OR", "NOT", "NAND", "NOR", "XOR", "XNOR", "BUF", "DFF"}

@dataclass
class GateNode:
    name: str; gate_type: str; inputs: List[str]; output: str

class UnifiedCircuit:
    def __init__(self, name: str):
        self.name, self.primary_inputs, self.primary_outputs = name, [], []
        self.gates, self.wires, self.dffs, self.comb_order = {}, set(), [], []
    def add_pi(self, wire: str):
        if wire not in self.primary_inputs: self.primary_inputs.append(wire); self.wires.add(wire)
    def add_po(self, wire: str):
        if wire not in self.primary_outputs: self.primary_outputs.append(wire); self.wires.add(wire)
    def add_gate(self, name: str, gate_type: str, inputs: List[str], output: str):
        gtype = gate_type.upper()
        assert gtype in SUPPORTED_GATES and output not in self.gates, f"Invalid gate: {output}"
        node = GateNode(name, gtype, list(inputs), output)
        self.gates[output] = node; self.wires.add(output)
        for inp in inputs: self.wires.add(inp)
        if gtype == "DFF": self.dffs.append(node)
    def compile_and_validate(self):
        for w in self.wires: assert w in self.primary_inputs or w in self.gates, f"Floating wire: {w}"
        in_deg, adj = {}, defaultdict(list)
        comb = [g for g in self.gates.values() if g.gate_type != "DFF"]
        for g in comb:
            deg = sum(1 for i in g.inputs if i in self.gates and self.gates[i].gate_type != "DFF")
            for i in g.inputs:
                if i in self.gates and self.gates[i].gate_type != "DFF": adj[i].append(g.output)
            in_deg[g.output] = deg
        q = deque([o for o, d in in_deg.items() if d == 0]); ordered = []
        while q:
            c = q.popleft(); ordered.append(self.gates[c])
            for nxt in adj[c]:
                in_deg[nxt] -= 1
                if in_deg[nxt] == 0: q.append(nxt)
        assert len(ordered) == len(comb), "Combinational loop!"
        self.comb_order = ordered
    def get_cone_of_influence(self, targets: List[str]) -> Set[str]:
        vis, q = set(targets), deque(targets)
        while q:
            w = q.popleft()
            if w in self.gates:
                for i in self.gates[w].inputs:
                    if i not in vis: vis.add(i); q.append(i)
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
            if not line: continue
            up = line.upper()
            if up.startswith("INPUT(") and line.endswith(")"): ckt.add_pi(line[6:-1].strip())
            elif up.startswith("OUTPUT(") and line.endswith(")"): ckt.add_po(line[7:-1].strip())
            elif "=" in line:
                lhs, rhs = line.split("=", 1); out_w, rhs = lhs.strip(), rhs.strip()
                po, pc = rhs.find("("), rhs.rfind(")")
                assert po != -1 and pc != -1, f"Syntax error: {line}"
                g_idx += 1; ckt.add_gate(f"G{g_idx}", rhs[:po].strip().upper(), [x.strip() for x in rhs[po+1:pc].split(",") if x.strip()], out_w)
        assert len(ckt.gates) > 0; ckt.compile_and_validate(); return ckt
    @staticmethod
    def from_verilog_text(v_code: str, name: str = "Anyms_V_DUT") -> "UnifiedCircuit":
        clean = re.sub(r"//.*", "", re.sub(r"/\*.*?\*/", "", v_code, flags=re.S))
        ckt, g_idx, aux_idx, clks = UnifiedCircuit(name), 0, 0, {"clk", "clock", "CLK", "CLOCK"}
        def exp_sigs(body: str) -> List[str]:
            vm = re.match(r"^\[\s*(\d+)\s*:\s*(\d+)\s*\]\s*(.+)$", body.strip())
            rnames = [x.strip() for x in (vm.group(3) if vm else body.strip()).split(",") if x.strip()]
            if not vm: return rnames
            m, l = int(vm.group(1)), int(vm.group(2)); st = -1 if m >= l else 1
            return [f"{rn}_{b}" for rn in rnames for b in range(m, l + st, st)]
        def nsig(tok: str) -> str:
            m = re.match(r"^([A-Za-z_]\w*)\s*\[\s*(\d+)\s*\]$", tok.strip())
            return f"{m.group(1)}_{m.group(2)}" if m else tok.strip()
        apat = re.compile(r"always\s*@\s*\(\s*posedge\s+([A-Za-z_]\w*)\s*\)\s*(?:begin\s*(.*?)\s*end|([^;]+;))", flags=re.S)
        for m in apat.finditer(clean):
            clks.add(m.group(1))
            for st in (m.group(2) if m.group(2) is not None else m.group(3)).split(";"):
                st = st.strip()
                if not st: continue
                lhs, rhs = st.split("<=" if "<=" in st else "=", 1); g_idx += 1
                ckt.add_gate(f"DFF_{g_idx}", "DFF", [nsig(rhs)], nsig(lhs))
        for raw in apat.sub("", clean).split(";"):
            st = " ".join(raw.strip().split())
            if not st or st.startswith("module ") or st == "endmodule": continue
            if st.startswith("input "):
                for s in exp_sigs(st[6:]):
                    if s not in clks: ckt.add_pi(s)
            elif st.startswith("output "):
                for s in exp_sigs(re.sub(r"^output\s+(?:reg|wire)\s+", "output ", st)[7:]): ckt.add_po(s)
            elif st.startswith(("wire ", "reg ")): continue
            elif st.startswith("assign "):
                lhs, rhs = st[7:].strip().split("=", 1); out_w, rhs, inv = nsig(lhs), rhs.strip(), False
                if rhs.startswith("~(") and rhs.endswith(")"): inv, rhs = True, rhs[2:-1].strip()
                elif rhs.startswith("(") and rhs.endswith(")"): rhs = rhs[1:-1].strip()
                omap = {"&": "AND", "|": "OR", "^": "XOR"}
                fop = next((op for op in omap if op in rhs), None)
                if fop is None:
                    g_idx += 1; ckt.add_gate(f"G{g_idx}", "NOT" if rhs.startswith("~") else "BUF", [nsig(rhs[1:] if rhs.startswith("~") else rhs)], out_w)
                else:
                    rinps = []
                    for p in [x.strip() for x in rhs.split(fop) if x.strip()]:
                        if p.startswith("~"):
                            aux_idx += 1; iw = f"_inv_{aux_idx}"; g_idx += 1; ckt.add_gate(f"G{g_idx}", "NOT", [nsig(p[1:])], iw); rinps.append(iw)
                        else: rinps.append(nsig(p))
                    gt = {"AND": "NAND", "OR": "NOR", "XOR": "XNOR"}[omap[fop]] if inv else omap[fop]
                    g_idx += 1; ckt.add_gate(f"G{g_idx}", gt, rinps, out_w)
            else:
                gm = re.match(r"^(and|or|not|nand|nor|xor|xnor|buf)\s*(?:[A-Za-z_]\w*)?\s*\((.+)\)$", st, flags=re.I)
                assert gm is not None, f"Unsupported Verilog: {st}"
                pins = [nsig(p) for p in gm.group(2).split(",") if p.strip()]
                g_idx += 1; ckt.add_gate(f"G{g_idx}", gm.group(1).upper(), pins[1:], pins[0])
        assert len(ckt.gates) > 0; ckt.compile_and_validate(); return ckt


