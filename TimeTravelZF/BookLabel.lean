import TimeTravelZF.BookMatch

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Library
open Script.Scan Lowering
variable {x g l r : Term n} {R : Formula n}
namespace Partial
open Source.Quote Library.Encode
variable {w a b c d : Term n} {k : Nat} {xs : Fin k → Term n} {p q : Program k}
def termLabel (d : Nat) (w : Term n) (t : Num) := project d w (val (num t))

/-- Forget object indices, retaining the logical tree and protected numerical data. -/
def label (w : Term n) : Nat → F → Term n
  | _, .eq .. => tagTerm 0 .zero
  | _, .mem .. => tagTerm 1 .zero
  | _, .prec .. => tagTerm 2 .zero
  | _, .roof .. => tagTerm 3 .zero
  | _, .bank .. => tagTerm 4 .zero
  | d, .row t _ => tagTerm 5 (termLabel d w t)
  | d, .numEq t u => joinCode 6 (termLabel d w t) (termLabel d w u)
  | d, .lt t u => joinCode 7 (termLabel d w t) (termLabel d w u)
  | d, .neg A => tagTerm 8 (label w d A)
  | d, .conj A B => joinCode 9 (label w d A) (label w d B)
  | d, .ex A => tagTerm 10 (label w d A)
  | d, .exN A => tagTerm 11 (label w (d+1) A)

def Matches.formula {d : Nat} {σ : Nat → Num}
    (h : Matches Δ d (Env.nums w) (Env.nums g) σ) (A : F) :
    Proof Δ (.eq (label w d (A.substN σ)) (label g d A)) := by
  match A with
  | .eq .. | .mem .. | .prec .. | .roof .. | .bank .. => exact .refl _
  | .row t _ => exact mapTwo .nodeCode (.refl _) (h.term t)
  | .numEq t u | .lt t u =>
    exact mapTwo .nodeCode (.refl _) (mapTwo .pairCode (h.term t) (h.term u))
  | .neg A | .ex A => exact mapTwo .nodeCode (.refl _) (formula h A)
  | .exN A => exact mapTwo .nodeCode (.refl _) (formula h.more A)
  | .conj A B => exact mapTwo .nodeCode (.refl _) (mapTwo .pairCode (formula h A) (formula h B))
termination_by structural A

def renameLabel (same : Proof Δ (.eq (Env.nums w) (Env.nums g)))
    (d : Nat) (σ : Nat → Nat) (A : F) :
    Proof Δ (.eq (label w d (A.rename σ)) (label g d A)) := by
  have term (t : Num) : Proof Δ (.eq (termLabel d w t) (termLabel d g t)) :=
    mapTwo closeCode (.refl _) (mapTwo .pairCode (.refl _) same)
  match A with
  | .eq .. | .mem .. | .prec .. | .roof .. | .bank .. => exact .refl _
  | .row t _ => exact mapTwo .nodeCode (.refl _) (term t)
  | .numEq t u | .lt t u => exact mapTwo .nodeCode (.refl _) (mapTwo .pairCode (term t) (term u))
  | .neg A => exact mapTwo .nodeCode (.refl _) (renameLabel same d σ A)
  | .ex A => exact mapTwo .nodeCode (.refl _) (renameLabel same d (ZF.up σ) A)
  | .exN A => exact mapTwo .nodeCode (.refl _) (renameLabel same (d+1) σ A)
  | .conj A B => exact mapTwo .nodeCode (.refl _) (mapTwo .pairCode
      (renameLabel same d σ A) (renameLabel same d σ B))
termination_by structural A

def objectLift (w x : Term n) (A : F) :
    Proof Δ (.eq (label (Env.extended false w x) 0 A.lift) (label w 0 A)) :=
  renameLabel (.conjRight (Env.extendEq false w x)) 0 Nat.succ A

def numberLift (w x : Term n) (A : F) :
    Proof Δ (.eq (label (Env.extended true w x) 0 A.liftN) (label w 0 A)) :=
  (liftMatch w x).formula A

def numberInstance (A : F) (e : Num) (eq : Proof Δ (.eq x (.binary numberAt w (val (num e))))) :
    Proof Δ (.eq (label w 0 (A.instN e)) (label (Env.extended true w x) 0 A)) :=
  (instMatch e eq).formula A
end Partial
end TreeScan.Library

end TimeTravelZF.Aux.Replay.Numeric.Internal
