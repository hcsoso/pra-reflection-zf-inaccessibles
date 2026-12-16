import TimeTravelZF.LinkVaultDynamicQuantifiers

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
namespace Dynamic.Dispatch
open Frozen
variable {zs shelf : Term n} {driver : Program 4} {R : Formula n}
def send10 (a b c ctx w xs : Term n) :
    Proof Δ (supplies graphArgs 10 (pair a (pair b c)) ctx w xs (joinCode 2 a c)
      pathArg) := by
  let ys := fieldsAt 10 (pair a (pair b c)) ctx w xs
  have op : Proof Δ (.eq (.app (.proj 0) ys) (tagTerm 10 (pair a (pair b c)))) := .equation (.proj 0 ys)
  have tag := (firstEq op).eqTrans (headEq _ _)
  have data := (moreEq op).eqTrans (tailEq _ _)
  exact takeLt 10 _ tag (binaryComp .pairCode _ _ ys
    (graphRead (.equation (.proj 1 ys)) (.equation (.proj 2 ys)) (fixedEq 8 (fixedEq 2 (binaryComp .pairCode _ _ ys (firstField data) (secondField (secondField data))))))
    (fixedEq 0 (numeralEquation ys 0)))

def send11 (a b ctx w xs : Term n) :
    Proof Δ (supplies graphArgs 11 (pair a b) ctx w xs (joinCode 2 a b)
      pathArg) := by
  let ys := fieldsAt 11 (pair a b) ctx w xs
  have op : Proof Δ (.eq (.app (.proj 0) ys) (tagTerm 11 (pair a b))) := .equation (.proj 0 ys)
  have tag := (firstEq op).eqTrans (headEq _ _)
  have data := (moreEq op).eqTrans (tailEq _ _)
  exact skipLt 11 0 _ tag (takeLt 11 _ tag (binaryComp .pairCode _ _ ys
    (graphRead (.equation (.proj 1 ys)) (.equation (.proj 2 ys)) (fixedEq 8 (fixedEq 2 data)))
    (fixedEq 0 (numeralEquation ys 0))))

def send12 (a b ctx w xs : Term n) :
    Proof Δ (supplies graphArgs 12 (pair a b) ctx w xs (joinCode 1 a b)
      (Exit.get ctx xs (tagTerm 3 b))) := by
  let ys := fieldsAt 12 (pair a b) ctx w xs
  have op : Proof Δ (.eq (.app (.proj 0) ys) (tagTerm 12 (pair a b))) := .equation (.proj 0 ys)
  have tag := (firstEq op).eqTrans (headEq _ _)
  have data := (moreEq op).eqTrans (tailEq _ _)
  exact skipLt 11 1 _ tag (skipLt 12 0 _ tag (takeLt 12 _ tag (binaryComp .pairCode _ _ ys
    (graphRead (.equation (.proj 1 ys)) (.equation (.proj 2 ys)) (fixedEq 8 (fixedEq 1 data)))
    (graphRead (.equation (.proj 1 ys)) (.equation (.proj 2 ys)) (fixedEq 3 (secondField data))))))

def send13 (a b c ctx w xs : Term n) :
    Proof Δ (supplies graphArgs 13 (pair a (pair b c)) ctx w xs (joinCode 1 a c)
      (Exit.get ctx xs (joinCode 1 b c))) := by
  let ys := fieldsAt 13 (pair a (pair b c)) ctx w xs
  have op : Proof Δ (.eq (.app (.proj 0) ys) (tagTerm 13 (pair a (pair b c)))) := .equation (.proj 0 ys)
  have tag := (firstEq op).eqTrans (headEq _ _)
  have data := (moreEq op).eqTrans (tailEq _ _)
  exact skipLt 11 2 _ tag (skipLt 12 1 _ tag (skipLt 13 0 _ tag (takeLt 13 _ tag (binaryComp .pairCode _ _ ys
    (graphRead (.equation (.proj 1 ys)) (.equation (.proj 2 ys)) (fixedEq 8 (fixedEq 1 (binaryComp .pairCode _ _ ys (firstField data) (secondField (secondField data))))))
    (graphRead (.equation (.proj 1 ys)) (.equation (.proj 2 ys)) (fixedEq 1 (secondField data)))))))

def send14 (a ctx w xs : Term n) :
    Proof Δ (supplies graphArgs 14 a ctx w xs (joinCode 0 a a)
      pathArg) := by
  let ys := fieldsAt 14 a ctx w xs
  have op : Proof Δ (.eq (.app (.proj 0) ys) (tagTerm 14 a)) := .equation (.proj 0 ys)
  have tag := (firstEq op).eqTrans (headEq _ _)
  have data := (moreEq op).eqTrans (tailEq _ _)
  exact skipLt 11 3 _ tag (skipLt 12 2 _ tag (skipLt 13 1 _ tag (skipLt 14 0 _ tag (takeLt 14 _ tag (binaryComp .pairCode _ _ ys
    (graphRead (.equation (.proj 1 ys)) (.equation (.proj 2 ys)) (fixedEq 8 (fixedEq 0 (binaryComp .pairCode _ _ ys data data))))
    (fixedEq 0 (numeralEquation ys 0)))))))

def send15 (a b c ctx w xs : Term n) :
    Proof Δ (supplies graphArgs 15 (pair a (pair b c)) ctx w xs (joinCode 1 c a)
      (Exit.get ctx xs (joinCode 1 c b))) := by
  let ys := fieldsAt 15 (pair a (pair b c)) ctx w xs
  have op : Proof Δ (.eq (.app (.proj 0) ys) (tagTerm 15 (pair a (pair b c)))) := .equation (.proj 0 ys)
  have tag := (firstEq op).eqTrans (headEq _ _)
  have data := (moreEq op).eqTrans (tailEq _ _)
  exact skipLt 11 4 _ tag (skipLt 12 3 _ tag (skipLt 13 2 _ tag (skipLt 14 1 _ tag (skipLt 15 0 _ tag (takeLt 15 _ tag (binaryComp .pairCode _ _ ys
    (graphRead (.equation (.proj 1 ys)) (.equation (.proj 2 ys)) (fixedEq 8 (fixedEq 1 (binaryComp .pairCode _ _ ys (secondField (secondField data)) (firstField data)))))
    (graphRead (.equation (.proj 1 ys)) (.equation (.proj 2 ys)) (fixedEq 1 (binaryComp .pairCode _ _ ys (secondField (secondField data)) (firstField (secondField data)))))))))))

def send16 (a b c ctx w xs : Term n) :
    Proof Δ (supplies graphArgs 16 (pair a (pair b c)) ctx w xs (joinCode 0 b c)
      pathArg) := by
  let ys := fieldsAt 16 (pair a (pair b c)) ctx w xs
  have op : Proof Δ (.eq (.app (.proj 0) ys) (tagTerm 16 (pair a (pair b c)))) := .equation (.proj 0 ys)
  have tag := (firstEq op).eqTrans (headEq _ _)
  have data := (moreEq op).eqTrans (tailEq _ _)
  exact skipLt 11 5 _ tag (skipLt 12 4 _ tag (skipLt 13 3 _ tag (skipLt 14 2 _ tag (skipLt 15 1 _ tag (skipLt 16 0 _ tag (binaryComp .pairCode _ _ ys
    (graphRead (.equation (.proj 1 ys)) (.equation (.proj 2 ys)) (fixedEq 8 (fixedEq 0 (secondField data))))
    (fixedEq 0 (numeralEquation ys 0))))))))
end Dynamic.Dispatch
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
