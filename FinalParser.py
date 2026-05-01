import re
import time
from FinalMainBase import Algorithm2 as Algorithm2_base
from FinalMainImprov import Algorithm2 as Algorithm2_improv


class Formula:
    pass

class Forall(Formula):
    def __init__(self, var, formula):
        self.var = var
        self.formula = formula
    def __str__(self):
        return f"∀{self.var}.{self.formula}"
    def __repr__(self):
        return f"Forall({self.var!r}, {self.formula!r})"

class Exists(Formula):
    def __init__(self, var, formula):
        self.var = var
        self.formula = formula
    def __str__(self):
        return f"∃{self.var}.{self.formula}"
    def __repr__(self):
        return f"Exists({self.var!r}, {self.formula!r})"

class Atomic(Formula):
    def __init__(self, name, vars=[]):
        self.name = name
        self.vars = vars
    def __str__(self):
        if self.vars:
            return f"{self.name}({', '.join(self.vars)})"
        return self.name
    def __repr__(self):
        return f"Atomic({self.name!r}, {self.vars!r})"

class Not(Formula):
    def __init__(self, formula):
        self.formula = formula
    def __str__(self):
        return f"¬{self.formula}"
    def __repr__(self):
        return f"Not({self.formula!r})"

class And(Formula):
    def __init__(self, left, right):
        self.left = left
        self.right = right
    def __str__(self):
        return f"({self.left} ∧ {self.right})"
    def __repr__(self):
        return f"And({self.left!r}, {self.right!r})"
    
class Or(Formula):
    def __init__(self, left, right):
        self.left = left
        self.right = right
    def __str__(self):
        return f"({self.left} V {self.right})"
    def __repr__(self):
        return f"Or({self.left!r}, {self.right!r})"

class Implies(Formula):
    def __init__(self, left, right):
        self.left = left
        self.right = right
    def __str__(self):
        return f"({self.left} → {self.right})"
    def __repr__(self):
        return f"Implies({self.left!r}, {self.right!r})"
    


def parse_fol(s: str):
    tokens = tokenize(s)
    parser = Parser(tokens)
    return parser.parse_formula()

def tokenize(s: str):
    token_spec = [
        ("FORALL",   r"∀"),
        ("EXISTS",   r"∃"),
        ("NOT",      r"¬"),
        ("AND",      r"∧"),
        ("OR",       r"∨|V"),   
        ("IMPLIES",  r"→"),
        ("LBRAC",   r"\("),
        ("RBRAC",   r"\)"),
        ("DOT",      r"\."),
        ("COMMA",    r","),
        ("NAME",     r"[A-Za-z_][A-Za-z0-9_]*"),  
    ]
    tok_re = "|".join(f"(?P<{name}>{pattern})" for name, pattern in token_spec)
    tokens = []
    for m in re.finditer(tok_re, s):
        kind = m.lastgroup
        value = m.group()
        tokens.append((kind, value))
    tokens.append(("END", ""))
    return tokens

class Parser:
    def __init__(self, tokens):
        self.tokens = tokens
        self.pos = 0

    def peek(self):
        return self.tokens[self.pos][0]

    def peek_val(self):
        return self.tokens[self.pos][1]

    def consume(self, expected_kind=None):
        kind, val = self.tokens[self.pos]
        if expected_kind and kind != expected_kind:
            raise SyntaxError("Invalid syntax")
        self.pos += 1
        return val

    def parse_formula(self):
        return self.parse_implies()

    def parse_implies(self):
        left = self.parse_or()
        if self.peek() == "IMPLIES":
            self.consume("IMPLIES")
            right = self.parse_implies()   
            return Implies(left, right)
        return left

    def parse_or(self):
        left = self.parse_and()
        while self.peek() == "OR":
            self.consume("OR")
            right = self.parse_and()
            left = Or(left, right)
        return left

    def parse_and(self):
        left = self.parse_unary()
        while self.peek() == "AND":
            self.consume("AND")
            right = self.parse_unary()
            left = And(left, right)
        return left

    def parse_unary(self):
        if self.peek() == "NOT":
            self.consume("NOT")
            operand = self.parse_unary()
            return Not(operand)
        if self.peek() in ("FORALL", "EXISTS"):
            return self.parse_quantifier()
        return self.parse_primary()

    def parse_quantifier(self):
        kind = self.consume()               
        var = self.consume("NAME")          
        self.consume("DOT")                
        body = self.parse_unary()           
        if kind == "∀":
            return Forall(var, body)
        else:
            return Exists(var, body)

    def parse_primary(self):
        if self.peek() == "LBRAC":
            self.consume("LBRAC")
            formula = self.parse_formula()
            self.consume("RBRAC")
            return formula
        if self.peek() == "NAME":
            return self.parse_atomic()
        raise SyntaxError("Invalid syntax")

    def parse_atomic(self):
        name = self.consume("NAME")
        if self.peek() == "LBRAC":
            self.consume("LBRAC")
            args = [self.consume("NAME")]
            while self.peek() == "COMMA":
                self.consume("COMMA")
                args.append(self.consume("NAME"))
            self.consume("RBRAC")
            return Atomic(name, args)
        return Atomic(name, [])
    

provable_base = 0
provable_improv = 0

times_base = []
times_improv = []

with open("formulas.txt", "r", encoding="utf-8") as f:
    tests = [line.strip() for line in f if line.strip()]

for idx, text in enumerate(tests, 1):
    try:
        parsed = parse_fol(text)

        print(f"\n{idx}: {text}")

        #Base version
        start = time.perf_counter()
        result_base = Algorithm2_base(parsed)
        t_base = time.perf_counter() - start
        times_base.append(t_base)

        if result_base is not False:
            provable_base += 1

        #Improved version
        start = time.perf_counter()
        result_improv = Algorithm2_improv(parsed)
        t_improv = time.perf_counter() - start
        times_improv.append(t_improv)

        if result_improv is not False:
            provable_improv += 1

        print(f"Base:    {t_base:.4f}s | Result: {result_base}")
        print(f"Improved:{t_improv:.4f}s | Result: {result_improv}")

    except Exception as e:
        print(f"FAILED: {text}")
        print(f"Error: {e}")


print("\n--- RESULTS ---")
print(f"Total formulas: {len(tests)}")

print("\nBase Algorithm:")
print(f"  Provable: {provable_base}")
print(f"  Success Rate: {provable_base/len(tests)*100:.1f}%") 
print(f"  Avg time: {sum(times_base)/len(times_base):.4f}s")
print(f"  Total time: {sum(times_base):.4f}s") 

print("\nImproved Algorithm:")
print(f"  Provable: {provable_improv}")
print(f"  Success Rate: {provable_improv/len(tests)*100:.1f}%") 
print(f"  Avg time: {sum(times_improv)/len(times_improv):.4f}s")
print(f"  Total time: {sum(times_improv):.4f}s") 

