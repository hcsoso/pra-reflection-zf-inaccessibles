import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedInstantiationLink

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA
variable {n : Nat} {Δ : List (Formula n)}
namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}
namespace ProofTree.Path.Retain.Related.Instantiation
open Inputs Inputs.Archive Inputs.Archive.Links ObjectWalk
open Arithmetic.Certificate
open Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
open Assembly
open Cert (header pointer)
open Cert.Vault.Correspondence (agreement)
set_option maxRecDepth 6500
set_option maxHeartbeats 650000


namespace ShiftLink
open NumberFormula (restrictSlots nextSlots initialSlots)

variable {op : Program 3}

open NumberFormula.ShiftLink (changeObjects)
variable (F : Frame op Δ t v f y g)
include F

def Frame.same : Proof Δ (compatible g f) :=
  let e := compatibleAt (Δ := Δ) op (snd t) f (depth y t)
  .conjIntro (e.conjLeft.eqTrans (mapOne _ F.target)).symmEq
    (e.conjRight.eqTrans (mapOne _ F.target)).symmEq

def Frame.tag : Proof Δ (.eq (hd g) (hd f)) := (Links.weak F.same).conjLeft

def Frame.numbers (A : AgreementAt op) : Proof Δ (agreement y v g f) :=
  ((A F.reg F.rd).eqTrans (mapTwo _ F.target (.refl _))).symmEq

def Frame.pairPoints {idx : Nat} (lt : idx ≤ 2) (tag : Proof Δ (.eq (hd f) (.numeral idx))) :
    Proof Δ (.conj (.eq (Env.get (Env.obj y) (lhs g)) (Env.get (Env.obj v) (lhs f)))
      (.eq (Env.get (Env.obj y) (rhs g)) (Env.get (Env.obj v) (rhs f)))) :=
  let e := (low op (snd t) (depth y t) idx (by omega) tag).symmEq.eqTrans F.target |>.symmEq
  let b := mapOne .rightCode (mapOne .pred e)
  .conjIntro (mapTwo getDefault F.objects (mapOne .leftCode b))
    (mapTwo getDefault F.objects (mapOne .rightCode b))

def Frame.single {idx : Nat} (_lo : 3 ≤ idx) (lt : idx ≤ 4)
    (tag : Proof Δ (.eq (hd f) (.numeral idx))) :
    Proof Δ (.eq (Env.get (Env.obj y) (tl g)) (Env.get (Env.obj v) (tl f))) :=
  let e := (low op (snd t) (depth y t) idx (by omega) tag).symmEq.eqTrans F.target |>.symmEq
  mapTwo getDefault F.objects (mapOne .rightCode (mapOne .pred e))

def Frame.rowPoint (tag : Proof Δ (.eq (hd f) (.numeral 5))) :
    Proof Δ (.eq (Env.get (Env.obj y) (rhs g)) (Env.get (Env.obj v) (rhs f))) :=
  let e := Instantiation.row op (snd t) (depth y t) tag
  mapTwo getDefault F.objects ((mapOne .rightCode (mapOne .rightCode (mapOne .pred F.target.symmEq))).eqTrans e)

def Frame.move (old : Proof Δ (Joint.valid a g s m (Env.obj y))) :
    Proof Δ (Joint.valid a f s m (Env.obj v)) :=
  changeObjects F.objects (moveJoint op (depth y t) (snd t) (Track.Batch.changeRight F.target.symmEq old))

def Frame.under (P : Formula n) : Frame op (P :: Δ) t v f y g :=
  ⟨PRA.under P F.reg,PRA.under P F.target,PRA.under P F.objects,PRA.under P F.room,PRA.under P F.rd⟩

def Frame.leaf (A : AgreementAt op) {log : Term n}
    (old : Proof Δ (valid N p s log y g x c)) (stop : Proof Δ (Cert.terminalTag f)) :
    Proof Δ (valid N p s log v f x (node (header f x v (pointer c)) .zero .zero)) :=
  RebuildRows.terminal F.same (F.numbers A) old stop (fun h => (F.under _).move h)

end ShiftLink
end ProofTree.Path.Retain.Related.Instantiation
end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
