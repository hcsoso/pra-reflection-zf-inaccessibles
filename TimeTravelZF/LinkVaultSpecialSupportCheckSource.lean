import TimeTravelZF.LinkVaultSpecialSupportCheckAdmit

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
namespace Support
open Birth
namespace Check
namespace Origin
variable {labels shelf zs : Term n}
def insMatrix (c : Term n) := Term.unary (TriggerKeys.matrix TriggerKeys.keepFirst) c
def colMatrix (c : Term n) := Term.unary (TriggerKeys.matrix TriggerKeys.swapFirst) c

def leftHole (c : Term n) :=
  tagTerm 10 (targetJoin (joinCode 1 .zero .one) (neg (insMatrix c)))
def rightHole (c : Term n) :=
  tagTerm 10 (targetJoin (joinCode 2 .zero .one)
    (targetJoin (insMatrix c) (neg (joinCode 1 .zero .one))))
def colHole (a c : Term n) :=
  let d := colMatrix c
  tagTerm 10 (targetJoin (joinCode 1 .zero (plus a (.numeral 2)))
    (targetJoin (tagTerm 10 d) (neg (tagTerm 10 (targetJoin (joinCode 1 .zero (.numeral 2)) d)))))

def insertKey (i b c : Term n) :
    Proof Δ (.eq (.unary TriggerKeys.insertKey (pair i (pair b c)))
      (tagTerm 10 (targetJoin (joinCode 2 (plus i .one) .zero)
        (targetJoin (joinCode 2 .zero (plus b .one))
          (targetJoin (neg (leftHole c)) (neg (rightHole c))))))) := by
  let ys : Fin 1 → Term n := Fin.cases (pair i (pair b c)) Fin.elim0
  have idx : Proof Δ (.eq (.app .leftCode ys) i) := pairFields.left _ _
  have t : Proof Δ (.eq (.app .rightCode ys) (pair b c)) := pairFields.right _ _
  have bd := (unaryComp .leftCode _ ys t).eqTrans (pairFields.left _ _)
  have data := (unaryComp .rightCode _ ys t).eqTrans (pairFields.right _ _)
  have mat := unaryComp (TriggerKeys.matrix TriggerKeys.keepFirst) _ ys data
  have z := numeralEquation (Δ := Δ) ys 0
  have o := numeralEquation (Δ := Δ) ys 1
  exact fixedEq 10 (Separate.joined (fixedEq 2 (binaryComp .pairCode _ _ ys
    (binaryComp .add _ _ ys idx o) z)) (Separate.joined (fixedEq 2
      (binaryComp .pairCode _ _ ys z (binaryComp .add _ _ ys bd o))) (Separate.failureEq mat)))

def collectionKey (a c : Term n) :
    Proof Δ (.eq (.unary TriggerKeys.collectKey (pair a c)) (tagTerm 10 (neg (colHole a c)))) := by
  let ys : Fin 1 → Term n := Fin.cases (pair a c) Fin.elim0
  have idx : Proof Δ (.eq (.app .leftCode ys) a) := pairFields.left _ _
  have data : Proof Δ (.eq (.app .rightCode ys) c) := pairFields.right _ _
  have mat := unaryComp (TriggerKeys.matrix TriggerKeys.swapFirst) _ ys data
  have z := numeralEquation (Δ := Δ) ys 0
  have two := numeralEquation (Δ := Δ) ys 2
  have old := binaryComp .add _ _ ys idx two
  exact fixedEq 10 (fixedEq 8 (fixedEq 10 (Separate.joined
    (fixedEq 1 (binaryComp .pairCode _ _ ys z old))
    (Separate.joined (fixedEq 10 mat) (fixedEq 8 (fixedEq 10
      (Separate.joined (fixedEq 1 (binaryComp .pairCode _ _ ys z two)) mat)))))))
end Origin
end Check
end Support
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
