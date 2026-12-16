import TimeTravelZF.AnchorCut

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Anchor
open Script.Scan Grid Birth
variable {s N g h x y t a b c d i j r u v z k m : Term n}

def distinct : (i j : Nat) → i ≠ j → Proof Δ (Formula.eq (.numeral i) (.numeral j)).neg
  | 0, 0, h => False.elim (h rfl)
  | 0, j+1, _ => .impIntro (.impElim (.succNotZero (.numeral j)) (Proof.symmEq assumeEq))
  | i+1, 0, _ => .succNotZero (.numeral i)
  | i+1, j+1, h =>
    .impIntro (.impElim (PRA.under _ (distinct i j (fun e => h (congrArg Nat.succ e))))
      (.impElim (.succInj (.numeral i) (.numeral j)) assumeEq))

def branch (op : Program 3) (i : Nat) (yes no : Program 3) :=
  ifOne (equalP op (constNat 3 i)) yes no

def choose (op term pad cut : Program 3) :=
  branch op 2 cut (branch op 1 pad (branch op 3 pad (branch op 6 pad (branch op 8 pad term))))

variable {ys : Fin 3 → Term n} {op term pad cut yes no : Program 3} {l : Nat}

def omitTag (i : Nat) (e : Proof Δ (.eq (.app op ys) (.numeral l))) (ne : l ≠ i)
    (p : Proof Δ (.eq (.app no ys) a)) :
    Proof Δ (.eq (.app (branch op i yes no) ys) a) :=
  Orient.selectNo (Orient.equalNo e (numeralEquation ys i) (distinct l i ne)) p

def hitTag (e : Proof Δ (.eq (.app op ys) (.numeral l))) (p : Proof Δ (.eq (.app yes ys) a)) :
    Proof Δ (.eq (.app (branch op l yes no) ys) a) :=
  Orient.selectYes (Orient.equalYes e (numeralEquation ys l)) p

def structuralSelect (h : l = 1 ∨ l = 3 ∨ l = 6 ∨ l = 8)
    (e : Proof Δ (.eq (.app op ys) (.numeral l))) (p : Proof Δ (.eq (.app pad ys) a)) :
    Proof Δ (.eq (.app (choose op term pad cut) ys) a) := by
  by_cases h1 : l = 1
  · subst l
    exact omitTag 2 e (by decide) (hitTag e p)
  by_cases h3 : l = 3
  · subst l
    exact omitTag 2 e (by decide) (omitTag 1 e (by decide) (hitTag e p))
  by_cases h6 : l = 6
  · subst l
    exact omitTag 2 e (by decide) (omitTag 1 e (by decide) (omitTag 3 e (by decide) (hitTag e p)))
  have h8 : l = 8 := ((h.resolve_left h1).resolve_left h3).resolve_left h6
  subst l
  exact omitTag 2 e (by decide) (omitTag 1 e (by decide) (omitTag 3 e (by decide)
      (omitTag 6 e (by decide) (hitTag e p))))

def terminalSelect (h : l ≠ 2 ∧ l ≠ 1 ∧ l ≠ 3 ∧ l ≠ 6 ∧ l ≠ 8)
    (e : Proof Δ (.eq (.app op ys) (.numeral l))) (p : Proof Δ (.eq (.app term ys) a)) :
    Proof Δ (.eq (.app (choose op term pad cut) ys) a) :=
  omitTag 2 e h.1 (omitTag 1 e h.2.1 (omitTag 3 e h.2.2.1
    (omitTag 6 e h.2.2.2.1 (omitTag 8 e h.2.2.2.2 p))))

end TreeScan.Travel.Anchor

end TimeTravelZF.Aux.Replay.Numeric.Internal
