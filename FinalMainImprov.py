import time

class Formula:
    pass

class Forall():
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

class Solver:
    def __init__(self, left, right):
        self.left = left
        self.right = right
    def __str__(self):
        left_str = ", ".join(str(f) for f in self.left)
        right_str = ", ".join(str(f) for f in self.right)
        return f"{left_str} ⊢ {right_str}"
    def __repr__(self):  
        return f"Solver(left={self.left}, right={self.right})"


def axiom(Solver):
    left_side = set()
    for i in Solver.left:
        if type(i) is Atomic:
            i.vars = sorted(i.vars)
        left_side.add(str(i))

    right_side = set()
    for i in Solver.right:
        if type(i) is Atomic:
            i.vars = sorted(i.vars)
        right_side.add(str(i))
    return bool(left_side & right_side)

def find_terms(Solver):
    terms = {
                "left" : [],
                "right" : []
    }
    for i in Solver.right:
        terms["right"].append(type(i).__name__)

    for j in Solver.left:
        terms["left"].append(type(j).__name__)
    
    return terms

def fresh_var():
    global fresh_count
    fresh_count += 1
    return f"t{fresh_count}"  

def replace(line, old_var, new_var): 
    if isinstance(line, Atomic):
        new_vars = [new_var if v == old_var else v for v in line.vars]
        return Atomic(line.name, new_vars)
    
    elif isinstance(line, Not):
        return Not(replace(line.formula, old_var, new_var))
    
    elif isinstance(line, And):
        return And(
            replace(line.left, old_var, new_var),
            replace(line.right, old_var, new_var)
        )
    
    elif isinstance(line, Or):
        return Or(
            replace(line.left, old_var, new_var),
            replace(line.right, old_var, new_var)
        )
    
    elif isinstance(line, Implies):
        return Implies(
            replace(line.left, old_var, new_var),
            replace(line.right, old_var, new_var)
        )
    
    elif isinstance(line, Forall):
        if line.var == old_var:
            return line  
        return Forall(line.var, replace(line.formula, old_var, new_var))
    
    elif isinstance(line, Exists):
        if line.var == old_var:
            return line  
        return Exists(line.var, replace(line.formula, old_var, new_var))
    
    return line  

def second_check(term):
    left_side = {"And", "Not", "Exists"}
    right_side = {"Or", "Implies", "Not", "Forall"}
    
    left = [(idx, x) for idx, x in enumerate(term["left"]) if x in left_side]
    right = [(idx, x) for idx, x in enumerate(term["right"]) if x in right_side]
    
    if not left and not right:
        return None
    
    return {"left": left, "right": right}

def third_check(term):
    left_side = {"Or", "Implies"}
    right_side = {"And"}
    
    left = [(idx, x) for idx, x in enumerate(term["left"]) if x in left_side]
    right = [(idx, x) for idx, x in enumerate(term["right"]) if x in right_side]
    
    if not left and not right:
        return None
    
    return {"left": left, "right": right}

def fourth_check(term):
    left_side = {"Forall"}
    right_side = {"Exists"}
    
    left = [(idx, x) for idx, x in enumerate(term["left"]) if x in left_side]
    right = [(idx, x) for idx, x in enumerate(term["right"]) if x in right_side]

    if not left and not right:
        return None
    
    return {"left": left, "right": right}

def second_statement(line, second_terms):
    if second_terms["left"]:
        idx, rule = second_terms["left"][0]  
        
        if rule == "Not":
            return left_not(line, idx)
        elif rule == "And":
            return left_and(line, idx)
        elif rule == "Exists":
            return left_exists(line, idx)
    
    if second_terms["right"]:
        idx, rule = second_terms["right"][0]  
        
        if rule == "Implies":
            return right_implies(line, idx)
        elif rule == "Or":
            return right_or(line, idx)
        elif rule == "Forall":
            return right_forall(line, idx)
        elif rule == "Not":
            return right_not(line, idx)
    return None

def third_statement(line, third_terms):
    if third_terms["left"]:
        idx, rule = third_terms["left"][0]

        if rule == "Or":
            return left_or(line, idx)
        elif rule == "Implies":
            return left_implies(line, idx)
    
    if third_terms["right"]:
        idx, rule = third_terms["right"][0]

        if rule == "And":
            return right_and(line, idx)

    return None   


def fourth_statement(line, fourth_terms, avaliable, all_terms):
    if fourth_terms["left"] and fourth_terms["right"]:
        if not equal_counter:
            if fourth_terms["left"]:
                idx, rule = fourth_terms["left"][0]

                if rule == "Forall":
                    if str(line.left) not in equal_counter.keys():
                        equal_counter[str(line.left)] = 1
                    else:
                        equal_counter[str(line.left)] +=1
                    return left_forall(line, idx, avaliable)
        elif (str(line.right) in equal_counter and str(line.left) in equal_counter) and equal_counter[str(line.right)] > equal_counter[str(line.left)]:
            if fourth_terms["left"]:
                idx, rule = fourth_terms["left"][0]

                if rule == "Forall":
                    if str(line.left) not in equal_counter.keys():
                        equal_counter[str(line.left)] = 1
                    else:
                        equal_counter[str(line.left)] +=1
                    return left_forall(line, idx, avaliable)
        else:
            if fourth_terms["right"]:
                idx, rule = fourth_terms["right"][0]
                
                if rule == "Exists":
                    if str(line.right) not in equal_counter.keys():
                        equal_counter[str(line.right)] = 1
                    else:
                        equal_counter[str(line.right)] +=1
                    return right_exists(line, idx, avaliable)
    
    
    if fourth_terms["left"]:
        if len(fourth_terms["left"]) > 1:
            for idx, rule in fourth_terms["left"]:
                if str(line.left[idx]) in l_forall_count:
                    continue
                l_forall_count.append(str(line.left[idx])) 
                return left_forall(line, idx, avaliable)

        idx, rule = fourth_terms["left"][0]

        if rule == "Forall":
            return left_forall(line, idx, avaliable)
        
    if fourth_terms["right"]:
        if len(fourth_terms["right"]) > 1:
            for idx, rule in fourth_terms["right"]:
                if str(line.right[idx]) in r_exists_count:
                    continue
                r_exists_count.append(str(line.right[idx])) 
                return right_exists(line, idx, avaliable)
        idx, rule = fourth_terms["right"][0]
            
        if rule == "Exists":
            return right_exists(line, idx, avaliable)

def get_missing_var(formula_str, available):
    inner = formula_str[formula_str.index("(")+1 : formula_str.index(")")]
    vars_in_R = [v.strip() for v in inner.split(",")]
    
    if len(vars_in_R) > 1:
        return [var for var in available if var in vars_in_R]
    return []
        
def left_forall(line, idx, available):
    used = used_terms.get(str(line.left[idx]), set())
    all_terms_right = get_right_terms(line)

    if isinstance(line.left[idx].formula, Atomic):
        if line.left[idx].formula.name in all_terms_right:
            holder = [v for v in all_terms_right[line.left[idx].formula.name] if v.startswith('t')]

            available =  holder + [v for v in available if v not in holder]

    x = str(line.left[idx])
    existing = get_missing_var(x, available)
    available = [v for v in available if v not in existing]
    if not available:
        var = fresh_var()
    elif not used_terms:
        var = available[0]
        mark_used(line.left[idx], var)
    else:
        unused = [v for v in available if v not in used]
        if unused:
            var = unused[0]
            mark_used(line.left[idx], var)
        else:
            var = fresh_var()

    new_line = replace(line.left[idx].formula, line.left[idx].var, var)
    new_right = line.right
    new_left = line.left + [new_line]
    return Solver(new_left, new_right)
  

def right_exists(line, idx, available):
    all_terms_left = get_left_terms(line)

    if isinstance(line.right[idx].formula, Atomic):
        if line.right[idx].formula.name in all_terms_left:
            holder = [v for v in all_terms_left[line.right[idx].formula.name] if v.startswith('t')]
            print(holder)
            available =  holder + [v for v in available if v not in holder]
            print("New available: ", available)

    used = used_terms.get(str(line.right[idx]), set())
    x = str(line.right[idx])
    existing = get_missing_var(x, available)
    available = [v for v in available if v not in existing]

    if not available:
        var = fresh_var()
    elif not used_terms:
        var = available[0]
        mark_used(line.right[idx], var)
        print("ONE")
    else:
        unused = [v for v in available if v not in used]
        print("Unused: ", unused)
        if unused:
            var = unused[0]
            mark_used(line.right[idx], var)
            print("TWO")
        else:
            var = fresh_var()

    new_line = replace(line.right[idx].formula, line.right[idx].var, var)
    new_right = line.right + [new_line]
    new_left = line.left 
    return Solver(new_left, new_right)
   

def left_implies(line, idx): 
    A = line.left[idx].left
    B = line.left[idx].right

    new_leftA = line.left[:idx] + line.left[idx+1:]
    new_rightA = line.right + [A]

    new_leftB = line.left[:idx] + line.left[idx+1:] + [B]
    new_rightB = line.right

    return (Solver(new_leftA, new_rightA), Solver(new_leftB, new_rightB))

def right_and(line, idx):
    A = line.right[idx].left
    B = line.right[idx].right

    new_leftA = line.left
    new_rightA = line.right[:idx] + line.right[idx+1:] + [A]

    new_leftB = line.left
    new_rightB = line.right[:idx] + line.right[idx+1:] + [B]

    return (Solver(new_leftA, new_rightA), Solver(new_leftB, new_rightB))

def left_or(line, idx):
    A = line.left[idx].left
    B = line.left[idx].right

    new_leftA = line.left[:idx] + line.left[idx+1:] + [A]
    new_rightA = line.right

    new_leftB = line.left[:idx] + line.left[idx+1:] + [B]
    new_rightB = line.right

    return (Solver(new_leftA, new_rightA), Solver(new_leftB, new_rightB))

def right_implies(line, idx):
    new_left = line.left + [line.right[idx].left]
    new_right = line.right[:idx] + line.right[idx+1:] + [line.right[idx].right] 
    return Solver(new_left, new_right)

def left_not(line, idx):
    new_right = line.right + [line.left[idx].formula]
    new_left = line.left[:idx] + line.left[idx+1:]
    return Solver(new_left, new_right)

def left_and(line, idx):
    new_right = line.right
    new_left = line.left[:idx] + line.left[idx+1:] + [line.left[idx].left] + [line.left[idx].right]
    return Solver(new_left, new_right)

def left_exists(line, idx):
    new_line = replace(line.left[idx].formula, line.left[idx].var, fresh_var())
    new_right = line.right
    new_left = line.left[:idx] + line.left[idx+1:] + [new_line]
    return Solver(new_left, new_right)

def right_not(line, idx):
    new_right = line.right[:idx] + line.right[idx+1:]
    new_left = line.left + [line.right[idx].formula]
    return Solver(new_left, new_right)

def right_or(line, idx):
    new_left = line.left
    new_right = line.right[:idx] + line.right[:idx] + [line.right[idx].left] + [line.right[idx].right]
    return Solver(new_left, new_right)

def right_forall(line, idx):
    new_line = replace(line.right[idx].formula, line.right[idx].var, fresh_var())
    new_left = line.left
    new_right = line.right[:idx] + line.right[idx+1:] + [new_line]
    return Solver(new_left, new_right)

def get_used(formula): 
    return used_terms.get(str(formula), set())

def mark_used(formula, term): 
    key = str(formula)
    if key not in used_terms:
        used_terms[key] = set()
    used_terms[key].add(term)


def collect_terms(formula):
    def merge(target, source):
        for pred, vars in source.items():
            if pred not in target:
                target[pred] = []
            target[pred] = list(set(target[pred]) | set(vars))

    terms = {}
    if isinstance(formula, Atomic):
        pred = formula.name  
        terms[pred] = list(formula.vars)
    elif isinstance(formula, Not):
        merge(terms, collect_terms(formula.formula))
    elif isinstance(formula, (And, Or, Implies)):
        merge(terms, collect_terms(formula.left))
        merge(terms, collect_terms(formula.right))
    elif isinstance(formula, (Forall, Exists)):
        merge(terms, collect_terms(formula.formula))
    return terms

def get_all_terms(sequent):
    terms = {}
    for formula in sequent.left + sequent.right:
        for pred, vars in collect_terms(formula).items():
            if pred not in terms:
                terms[pred] = []
            terms[pred] = list(set(terms[pred]) | set(vars))
    return terms

def get_left_terms(sequent):
    terms = {}
    for formula in sequent.left:
        for pred, vars in collect_terms(formula).items():
            if pred not in terms:
                terms[pred] = []
            terms[pred] = list(set(terms[pred]) | set(vars))
    return terms

def get_right_terms(sequent):
    terms = {}
    for formula in sequent.right:
        for pred, vars in collect_terms(formula).items():
            if pred not in terms:
                terms[pred] = []
            terms[pred] = list(set(terms[pred]) | set(vars))
    return terms


fresh_count = 0 
used_terms = {}
l_forall_count = []
r_exists_count = []
equal_counter = {}

def Algorithm2(form):
    global used_terms
    global l_forall_count
    global r_exists_count
    global equal_counter
    global fresh_count
    fresh_count = 0 
    branches = []
    l_forall_count = []
    r_exists_count = []
    equal_counter = {}
    used_terms = {}
    branches.append(Solver([], [form]))
    max_amount = 20


    while (branches):
        new_branches = []
        for i in branches: 
            amount = len(i.left) + len(i.right)
            if amount > max_amount:
                print("Unproveable by infinity")
                return False
            terms = find_terms(i)
            if terms["left"].count("Atomic") + terms["right"].count("Atomic") > 10:
                print("Unproveable by infinity")
                return False
            if axiom(i): 
                print("Proveable", i)
                pass
            elif (second := second_check(terms)):                 
                update = second_statement(i, second)
                new_branches.append(update)
            elif (third := third_check(terms)):
                update1, update2 = third_statement(i, third)
                new_branches.append(update1)
                new_branches.append(update2)
    

            elif (fourth := fourth_check(terms)):
                all_terms = get_all_terms(i)
                original_terms = {j for vals in all_terms.values() for j in vals if j.startswith("t")}
                available = list(original_terms - get_used(i))
                update = fourth_statement(i, fourth, available, all_terms)
                new_branches.append(update)
            else:
                print("Unproveable")
                return False
        branches = new_branches
    
    