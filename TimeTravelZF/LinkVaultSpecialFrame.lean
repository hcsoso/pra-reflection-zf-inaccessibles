import TimeTravelZF.LinkVaultSpecial

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
namespace Vault
variable {vault ident : Term n}
namespace Special
variable {frame deps kind key : Term n}
def savedEq (w v kind k : Term n) :
    Proof Δ (.eq (Env.saved w v (pair kind k))
      (Env.packed kind k .zero (pair (push v (Env.obj w)) .zero))) := by
  let ys : Fin 3 → Term n := Fin.cases w (Fin.cases v (Fin.cases (pair kind k) Fin.elim0))
  have old : Proof Δ (.eq (.app (.proj 0) ys) w) := .equation (.proj 0 ys)
  have val : Proof Δ (.eq (.app (.proj 1) ys) v) := .equation (.proj 1 ys)
  have fields : Proof Δ (.eq (.app (.proj 2) ys) (pair kind k)) := .equation (.proj 2 ys)
  have reps := unaryComp .leftCode _ ys (unaryComp bindings _ ys old)
  have z := numeralEquation (Δ := Δ) ys 0
  exact binaryComp .pairCode _ _ ys (firstField fields)
    (binaryComp .pairCode _ _ ys (secondField fields)
      (binaryComp .pairCode _ _ ys z
        (binaryComp .pairCode _ _ ys (binaryComp .nodeCode _ _ ys val reps) z)))

def savedKind (w v kind k : Term n) :
    Proof Δ (.eq (fst (Env.saved w v (pair kind k))) kind) :=
  (mapOne .leftCode (savedEq _ _ _ _)).eqTrans (pairFields.left _ _)

def savedKey (w v kind k : Term n) :
    Proof Δ (.eq (Exit.key (Env.saved w v (pair kind k))) k) :=
  (mapOne .leftCode ((mapOne .rightCode (savedEq _ _ _ _)).eqTrans
    (pairFields.right _ _))).eqTrans (pairFields.left _ _)

def savedLive (w v k : Term n) (h : Proof Δ (nonzeroTerm kind)) :
    Proof Δ (nonzeroTerm (fst (Env.saved w v (pair kind k)))) :=
  liveEq (savedKind _ _ _ _).symmEq h

def denialEq (m frame : Term n) :
    let y := plus m (.numeral 2)
    Proof Δ (.eq (.binary TriggerRecord.saveDenial m frame)
      (Travel.denial y (plus y .one) frame .zero)) := by
  let ys : Fin 2 → Term n := Fin.cases m (Fin.cases frame Fin.elim0)
  have y := binaryComp (Δ := Δ) .add (.proj 0) _ ys (.equation (.proj 0 ys)) (numeralEquation ys 2)
  exact fixedEq 6 (binaryComp .pairCode _ _ ys y
    (binaryComp .pairCode _ _ ys (binaryComp .add _ _ ys y (numeralEquation ys 1))
      (binaryComp .pairCode (.proj 1) _ ys (.equation (.proj 1 ys)) (numeralEquation ys 0))))

def frameOf (c : Term n) := fst (snd (snd (tl c)))
def recoverFrame (y t frame deps : Term n) :
    Proof Δ (.eq (frameOf (Travel.denial y t frame deps)) frame) :=
  (mapOne .leftCode ((mapOne .rightCode ((mapOne .rightCode (tailEq _ _)).eqTrans
    (pairFields.right _ _))).eqTrans (pairFields.right _ _))).eqTrans (pairFields.left _ _)

def ordinaryKind (pc w : Term n) : Proof Δ (.eq (fst (Exit.branch pc w)) .zero) :=
  (mapOne .leftCode (Exit.branchEq pc w)).eqTrans (pairFields.left _ _)

/-- Even an arbitrarily chosen proof table cannot turn a special denial
into evidence satisfying the ordinary annotation. -/
def excludes (h : Proof Δ (nonzeroTerm (fst frame)))
    (ok : Proof Δ (Annotation.claim N p s f (Travel.denial y t frame deps) a)) : Proof Δ .falsum := by
  have e := Proof.conjLeft ok
  have d := (recoverFrame y t frame deps).symmEq.eqTrans
    ((mapOne .leftCode (mapOne .rightCode (mapOne .rightCode
      (mapOne .rightCode (mapOne .pred e))))).eqTrans (recoverFrame _ _ _ _))
  exact .impElim h ((mapOne .leftCode d).eqTrans (ordinaryKind _ _))
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
