import TimeTravelZF.CertificateSessionMinimumContextTableRawStockNumberKnown
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.Joint.Stock.RawLeaf
open Program PRLogic PRA Scan
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Script.Scan TreeScan Lowering TreeScan.Library
open TreeScan.Travel TreeScan.Travel.Inputs
open TreeScan.Travel.Agreement.ProofTree.Depth
variable {n : Nat} {Δ : List (Formula n)} {x y z w a b d g : Term n}
set_option maxHeartbeats 700000
set_option maxRecDepth 6000
set_option pp.maxSteps 130
attribute [local irreducible] Arithmetic.Certificate.program
attribute [local irreducible] TreeScan.scan


namespace Calculation
open Number (val)
variable {p q l r u v c t : Term n}

/-- Each certificate node carries both endpoints and its hypothesis list. -/
def nil : Term n := tagTerm 1 .zero
def inc (a : Term n) := tagTerm 2 a
def same (a b c d : Term n) := Formula.conj (.eq a c) (.eq b d)
def left (x l : Term n) := Formula.conj (.eq l .one) (.eq (ctx (lhs x)) (ctx x))
def right (x r : Term n) := Formula.conj (.eq r .one) (.eq (ctx (rhs x)) (ctx x))

inductive Rule where
  | hyp | refl | symm | trans | succ | inject | add | mul | addZero | addSucc | mulZero | mulSucc
  deriving DecidableEq

def localTest (j : Rule) (x l r : Term n) : Formula n :=
  let A := TreeScan.shape x
  let B := instr x
  let C := TreeScan.shape (lhs x)
  let D := instr (lhs x)
  let E := TreeScan.shape (rhs x)
  let F := instr (rhs x)
  let I := lhs A
  let J := tl (rhs A)
  match j with
  | .hyp => Travel.mem (ctx x) (joinCode 6 A B)
  | .refl => .eq A B
  | .symm => .conj (left x l) (same A B D C)
  | .trans => .conj (left x l) (.conj (right x r) (.conj (same A B C F) (.eq D E)))
  | .succ => .conj (left x l) (same A B (inc C) (inc D))
  | .inject => .conj (left x l) (same C D (inc A) (inc B))
  | .add => .conj (left x l) (.conj (right x r) (same A B (joinCode 3 C E) (joinCode 3 D F)))
  | .mul => .conj (left x l) (.conj (right x r) (same A B (joinCode 4 C E) (joinCode 4 D F)))
  | .addZero => same A B (joinCode 3 B nil) B
  | .addSucc => same A B (joinCode 3 I (inc J)) (inc (joinCode 3 I J))
  | .mulZero => same A B (joinCode 4 I nil) nil
  | .mulSucc => same A B (joinCode 4 I (inc J)) (joinCode 3 (joinCode 4 I J) I)

theorem free (j : Rule) (x l r : Term n) : QuantifierFree (localTest j x l r) := by
  cases j with
  | hyp => exact .eq _ _
  | refl => exact .eq _ _
  | symm => exact .conj (.conj (.eq _ _) (.eq _ _)) (.conj (.eq _ _) (.eq _ _))
  | trans => exact .conj (.conj (.eq _ _) (.eq _ _)) (.conj (.conj (.eq _ _) (.eq _ _)) (.conj (.conj (.eq _ _) (.eq _ _)) (.eq _ _)))
  | succ => exact .conj (.conj (.eq _ _) (.eq _ _)) (.conj (.eq _ _) (.eq _ _))
  | inject => exact .conj (.conj (.eq _ _) (.eq _ _)) (.conj (.eq _ _) (.eq _ _))
  | add => exact .conj (.conj (.eq _ _) (.eq _ _)) (.conj (.conj (.eq _ _) (.eq _ _)) (.conj (.eq _ _) (.eq _ _)))
  | mul => exact .conj (.conj (.eq _ _) (.eq _ _)) (.conj (.conj (.eq _ _) (.eq _ _)) (.conj (.eq _ _) (.eq _ _)))
  | addZero => exact (.conj (.eq _ _) (.eq _ _))
  | addSucc => exact (.conj (.eq _ _) (.eq _ _))
  | mulZero => exact (.conj (.eq _ _) (.eq _ _))
  | mulSucc => exact (.conj (.eq _ _) (.eq _ _))

def options : List Rule := [.hyp,.refl,.symm,.trans,.succ,.inject,.add,.mul,.addZero,.addSucc,.mulZero,.mulSucc]
def anyOf (x l r : Term n) : List Rule → Formula n
  | [] => .falsum
  | j :: js => .imp (localTest j x l r).neg (anyOf x l r js)

theorem plain (x l r : Term n) (js : List Rule) : QuantifierFree (anyOf x l r js) := by
  induction js with
  | nil => exact .falsum
  | cons j js ih => exact .imp (.imp (free j _ _ _) .falsum) ih

theorem localSub (j : Rule) (x l r : Term n) :
    (localTest j (.var 0) (.var 1) (.var 2)).subst (Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.triple x l r) =
      localTest j x l r := by
  cases j <;> simp only [localTest,left,right,same,inc,nil,TreeScan.shape,TreeScan.instr,ctx,
    TreeScan.fields,lhs,rhs,hd,tl,Travel.mem,joinCode,tagTerm,Formula.subst,
    Term.subst_binary,Term.subst_unary,Pattern.substNum,Term.subst_zero,Term.subst_one,Term.subst] <;> rfl

theorem anySub (x l r : Term n) (js : List Rule) :
    (anyOf (.var 0) (.var 1) (.var 2) js).subst (Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.triple x l r) =
      anyOf x l r js := by
  induction js with
  | nil => rfl
  | cons j js ih => simp only [anyOf,Formula.neg,Formula.subst,localSub,ih]

def rule : Program 3 := Test.code (anyOf (.var 0) (.var 1) (.var 2) options)
def run (x : Term n) := Term.unary (TreeScan.scan rule) x
def valid (x : Term n) := Formula.eq (run x) .one

def inspect (h : Proof Δ (valid x)) :
    Proof Δ (anyOf x (run (lhs x)) (run (rhs x)) options) := by
  rw [← anySub]
  exact (Test.correct _ (plain _ _ _ _)).take (TreeScan.openAccepted h)

def choose {Δ : List (Formula n)} {js : List Rule} {j : Rule} (mem : j ∈ js) (h : Proof Δ (localTest j x l r)) :
    Proof Δ (anyOf x l r js) := by
  match js with
  | [] => exact False.elim (List.not_mem_nil mem)
  | k :: ks =>
    if eq : j = k then
      subst k
      exact .impIntro (.absurd (.impElim (.logical (.premise .zero)) (PRA.under _ h)))
    else
      exact .impIntro (choose ((List.mem_cons.mp mem).resolve_left eq) (PRA.under _ h))
termination_by structural js

def verify {j : Rule} (mem : j ∈ options) (nz : Proof Δ (nonzeroTerm x))
    (h : Proof Δ (localTest j x (run (lhs x)) (run (rhs x)))) : Proof Δ (valid x) := by
  have a := choose mem h
  rw [← anySub] at a
  exact (TreeScan.atLive rule nz).eqTrans ((Test.correct _ (plain _ _ _ _)).give a)

def casesOfRules {Δ : List (Formula n)} {R : Formula n} (js : List Rule)
    (step : ∀ j, Proof Δ (.imp (localTest j x l r) R))
    (h : Proof Δ (anyOf x l r js)) : Proof Δ R := by
  match js with
  | [] => exact .absurd h
  | j :: js =>
    exact casesOf h ((PRA.under _ (step j)).impElim (.logical (.premise .zero)))
      (casesOfRules js (fun t => PRA.under _ (step t)) (.logical (.premise .zero)))
termination_by structural js

end Calculation
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.Joint.Stock.RawLeaf
