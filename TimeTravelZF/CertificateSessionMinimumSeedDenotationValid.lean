import TimeTravelZF.CertificateSessionMinimumSeedDenotationCheck

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SeedDenotation
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Assembly
open Indexed (X W fetch scan)
open Translation (split leftAt rightAt fromLeft fromRight fromTail fromDeeper)
open DenialCode (termP atomP formP)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b d m i : Term n}
set_option maxHeartbeats 1000000

open TreeScan.Travel (fst)
open Descent (room)
open Bounds (inForm inAtom inTerm)

def scope {ar : Program 1} (ok : Proof Δ (Bounds.valid ar (room m d) x)) :
    Proof Δ (Bounds.valid ar (SeedDescent.room (TreeScan.Travel.pair m .zero) d) x) :=
  TreeScan.scopedBy (Script.Scan.needLive ok)
    (TreeScan.replaceBound (mapOne .succ (mapTwo .add (pairFields.left m .zero).symmEq (.refl d)))
      (.refl _) (TreeScan.slotBound ok))

def read {p : Program 2}
    (h : Proof Δ (.eq (.ternary (check p) (TreeScan.Travel.pair m .zero) d x) .one)) :
    Proof Δ (expression (.unary .succ m) (.binary p x d)) :=
  (mapTwo Expression.valid (.refl _) (mapOne .succ (pairFields.left m .zero).symmEq)).eqTrans (take h)

def termProof (m d : Term n) (ok : Proof Δ (inTerm (room m d) x)) :
    Proof Δ (expression (.unary .succ m) (arithmetic x d)) :=
  read (laws.termProof _ _ (scope ok))

def atomProof (m d : Term n) (ok : Proof Δ (inAtom (room m d) x)) :
    Proof Δ (expression (.unary .succ m) (atomic x d)) :=
  read (laws.atomProof _ _ (scope ok))

def formProof (m d : Term n) (ok : Proof Δ (inForm (room m d) x)) :
    Proof Δ (expression (.unary .succ m) (translated x d)) :=
  read ((tests.forms.prove laws.formLocal _ _ _).impElim (scope ok))

def actualProof (ok : Proof Δ (Uniform.admissible m x)) :
    Proof Δ (expression (.unary .succ m) (translated x .zero)) :=
  read (laws.accepted .zero ok)

def actualCodeEq :
    Proof Uniform.hypotheses (.eq Uniform.Fields.SeedInput.actualCode
      (translated (.var 1) .zero)) :=
  RootCode.yes _ _ (actualProof (.logical (.premise .zero)))

end TimeTravelZF.Arithmetic.Certificate.SeedDenotation
