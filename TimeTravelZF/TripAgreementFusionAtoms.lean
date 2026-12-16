import TimeTravelZF.TripAgreementFusionDepth

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace Fusion
open Library Library.Partial Lowering
open Inputs
open Inputs.Archive.Links.Cert.Vault.Dynamic (Across two)
variable {ys zs : Fin 3 → Term n} {P Q : Program 3}
namespace Form
open Inputs.Archive.Links.Cert.Vault
variable {mode : Bool}

def zero (d w x : Term n) : Proof Δ (goal .zero d w x) :=
  (congr false (Dynamic.emptyEq true _ _) (.refl _) (.refl _)).eqTrans
    ((Walk.atom false 0 (by decide) _ _ _).eqTrans (Dynamic.emptyEq true _ _).symmEq)

def atom (j : Nat) (lt : j < 5) (a d w x : Term n) :
    Proof Δ (goal (tagTerm j a) d w x) :=
  (congr false (Walk.atom true j lt _ _ _) (.refl _) (.refl _)).eqTrans
    ((Walk.atom false j lt _ _ _).eqTrans (Walk.atom true j lt _ _ _).symmEq)

def sourceRow (a d w : Term n) :
    Proof Δ (.eq (run true (tagTerm 5 a) d w) (tagTerm 5 (closeAt d w (fst a)))) := by
  let f := tagTerm 5 a
  let L := frame f d w
  exact (Walk.rowEq true a f L (unaryComp .leftCode _ _ (Walk.data true 5 a f L))).eqTrans
    (mapTwo .nodeCode (.refl _) (result true _ _ _ _))

def openRow (a d x : Term n) :
    Proof Δ (.eq (run false (tagTerm 5 a) d x) (tagTerm 5 (fillAt (pair d x) a))) :=
  (Walk.rowEq false a _ _ (Walk.data false 5 a _ _)).eqTrans
    (mapTwo .nodeCode (.refl _) (result false _ _ _ _))

/-- A source row stores a pair. Its closed image stores only the number term. -/
def row (a d w x : Term n) : Proof Δ (goal (tagTerm 5 a) d w x) :=
  (congr false (sourceRow a _ w) (.refl _) (.refl _)).eqTrans ((openRow _ d x).eqTrans
    ((mapTwo .nodeCode (.refl _) (term (fst a) d w x)).eqTrans (sourceRow _ _ _).symmEq))

def operands (mode : Bool) (j : Nat) (ok : j = 6 ∨ j = 7) (a b d v : Term n) :
    Proof Δ (.eq (run mode (joinCode j a b) d v)
      (joinCode j (.binary (Walk.op mode) a (pair d v)) (.binary (Walk.op mode) b (pair d v)))) :=
  (Walk.terms mode j ok _ _ _ _).eqTrans (mapTwo .nodeCode (.refl _)
    (mapTwo .pairCode (result mode _ _ _ _) (result mode _ _ _ _)))

def arithmetic (j : Nat) (ok : j = 6 ∨ j = 7) (a b d w x : Term n) :
    Proof Δ (goal (joinCode j a b) d w x) :=
  (congr false (operands true j ok a b _ w) (.refl _) (.refl _)).eqTrans
    ((operands false j ok _ _ d x).eqTrans
      ((mapTwo .nodeCode (.refl _) (mapTwo .pairCode (term a d w x) (term b d w x))).eqTrans
        (operands true j ok a b d _).symmEq))
end Form
end Fusion

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
