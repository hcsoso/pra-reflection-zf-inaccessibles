import TimeTravelZF.LinkVaultSpecialSupportCheckSourceWeightInduction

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
structure Trace (Δ : List (Formula n)) (N s labels log : Term n) where
  time : Proof Δ (.eq (size labels) (clock s))
  rows : Proof Δ (valid N labels log)

def Trace.draw (old : Trace Δ N s labels log) (x k : Term n) :
    Trace Δ N (output N s x k) (next labels k) log :=
  ⟨nextSize N x k old.time, advance old.rows (fun h => nextKeep _ h)⟩

def Trace.trip (old : Trace Δ N s labels log) (a d u v j z : Term n) :
    Trace Δ N (result s a d u v j z) labels log :=
  ⟨old.time.eqTrans (mapOne Lists.size (pairFields.left _ _)).symmEq,old.rows⟩

def Trace.cut (old : Trace Δ N s labels log) (g pc w xs a refs : Term n)
    (ok : Proof Δ (provesAt Library.rule l (push f ctx))) :
    Trace Δ N (Exit.dst N s g) (next labels (.numeral 2)) (Links.add N s g f ctx pc w xs l a refs log) :=
  ⟨nextSize N (index s g) _ old.time, Origin.cut _ _ _ _ _ _ _ (advance old.rows
    (fun h => nextKeep _ h)) ok⟩

def Trace.insert (old : Trace Δ N s labels log) (x y w : Term n)
    (sc : Proof Δ (fitsAt d c))
    (paid : Proof Δ (Internal.lower N (required (.unary TriggerKeys.insertKey (pair i (pair b c)))))) :
    let u := post N s x .zero
    let v := post N u y .zero
    let first := Mixed.after N u y log (leftHole c) (frameAt w (count s) (clock s) c 3 1)
    let second := Mixed.after N v y first (rightHole c) (frameAt w (count s) (clock s) c 4 1)
    Trace Δ N (post N v y .zero) (insertionTape labels c (Env.obj w)) second := by
  let u := post N s x .zero
  let v := post N u y .zero
  have len := stampSize N x c (Env.obj w) old.time
  have stamp := insertionLabel c (Env.obj w) old.time
  have grade := insertGrades paid
  have credit := Weight.credit TriggerKeys.keepFirst sc (.conjRight (.conjRight grade))
  have L := leftFact (Proof.conjLeft grade) credit stamp
  have R := rightFact (Proof.conjLeft (Proof.conjRight grade)) credit stamp
  have prev : Proof Δ (valid N (insertionTape labels c (Env.obj w)) log) :=
    advance old.rows (fun h => nextKeep _ (nextKeep _ (stampKeep _ _ h)))
  exact ⟨nextSize N y (.numeral 2) (nextSize N y (.numeral 2) len),
    record v y (record u y prev (admit w _ 3 L)) (admit w _ 4 R)⟩

def Trace.collect (old : Trace Δ N s labels log) (x w : Term n)
    (sc : Proof Δ (fitsAt d c))
    (paid : Proof Δ (Internal.lower N (required (.unary TriggerKeys.collectKey (pair a c))))) :
    let u := output N s x (.numeral 4)
    let fr := frameAt w (count s) (clock s) (pair a c) 5 5
    Trace Δ N (post N u x .zero) (collectionTape labels) (Mixed.after N u x log (colHole a c) fr) := by
  have grade := collectionGrades paid
  have credit := Weight.credit TriggerKeys.swapFirst sc (.conjRight grade)
  have prev := (old.draw x (.numeral 4)).draw x (.numeral 2)
  exact ⟨prev.time,record _ _ prev.rows (admit w _ 5
    (collectionFact _ _ _ (.conjLeft grade) credit))⟩
end Origin
end Check
end Support
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
