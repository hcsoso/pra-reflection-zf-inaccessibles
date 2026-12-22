import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedWalkAgreement
import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedInstanceCode

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA
variable {n : Nat} {Δ : List (Formula n)}
namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}
namespace ProofTree.Path.Retain.Related.NumberFormula
open Inputs Inputs.Archive Inputs.Archive.Links ObjectWalk
open Arithmetic.Certificate
open Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
open Assembly
open Cert (header pointer)
open Cert.Vault.Correspondence (agreement)
set_option maxRecDepth 6500
set_option maxHeartbeats 650000
namespace ShiftLink

def changeWorld (e : Proof Δ (.eq y v)) (s a x : Term n) :
    Proof Δ (.eq (world a s x y) (world a s x v)) :=
  mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) e))

def changeObjects (e : Proof Δ (.eq y v)) (old : Proof Δ (Joint.valid a g s m y)) :
    Proof Δ (Joint.valid a g s m v) :=
  .conjIntro ((mapTwo (paramCourse ObjectWalk.step) (.refl _) (changeWorld e.symmEq _ _ _)).eqTrans old.conjLeft)
    ((mapTwo (paramCourse ObjectWalk.step) (.refl _)
      (changeWorld (mapTwo (Lists.transform (.proj 1)) e.symmEq (.refl .one)) _ _ _)).eqTrans old.conjRight)

variable (F : Frame Δ t v f y g)
include F

def Frame.same : Proof Δ (compatible g f) :=
  let e := compatibleAt (Δ := Δ) g (depth y t)
  .conjIntro (e.conjLeft.eqTrans (mapOne _ F.target)) (e.conjRight.eqTrans (mapOne _ F.target))

def Frame.tag : Proof Δ (.eq (hd g) (hd f)) := (Links.weak F.same).conjLeft

def Frame.numbers : Proof Δ (agreement y v g f) :=
  (NumberFormula.agree _ F.reg F.rd).eqTrans (mapTwo _ F.target (.refl _))

def Frame.pairPoints {idx : Nat} (lt : idx ≤ 2) (tag : Proof Δ (.eq (hd f) (.numeral idx))) :
    Proof Δ (.conj (.eq (Env.get (Env.obj y) (lhs g)) (Env.get (Env.obj v) (lhs f)))
      (.eq (Env.get (Env.obj y) (rhs g)) (Env.get (Env.obj v) (rhs f)))) :=
  let e := (low (depth y t) idx (by omega) (F.tag.eqTrans tag)).symmEq.eqTrans F.target
  let b := mapOne .rightCode (mapOne .pred e)
  .conjIntro (mapTwo getDefault F.objects (mapOne .leftCode b))
    (mapTwo getDefault F.objects (mapOne .rightCode b))

def Frame.single {idx : Nat} (_lo : 3 ≤ idx) (lt : idx ≤ 4)
    (tag : Proof Δ (.eq (hd f) (.numeral idx))) :
    Proof Δ (.eq (Env.get (Env.obj y) (tl g)) (Env.get (Env.obj v) (tl f))) :=
  let e := (low (depth y t) idx (by omega) (F.tag.eqTrans tag)).symmEq.eqTrans F.target
  mapTwo getDefault F.objects (mapOne .rightCode (mapOne .pred e))

def Frame.rowPoint (tag : Proof Δ (.eq (hd f) (.numeral 5))) :
    Proof Δ (.eq (Env.get (Env.obj y) (rhs g)) (Env.get (Env.obj v) (rhs f))) :=
  let e := (NumberFormula.row (depth y t) (F.tag.eqTrans tag)).symmEq
  mapTwo getDefault F.objects (e.eqTrans (mapOne .rightCode (mapOne .rightCode (mapOne .pred F.target))))

def Frame.move (old : Proof Δ (Joint.valid a g s m (Env.obj y))) :
    Proof Δ (Joint.valid a f s m (Env.obj v)) :=
  changeObjects F.objects (Track.Batch.changeRight F.target (moveJoint _ old))

def Frame.under (P : Formula n) : Frame (P :: Δ) t v f y g :=
  ⟨PRA.under P F.reg,PRA.under P F.target,PRA.under P F.objects,PRA.under P F.room,PRA.under P F.rd⟩

def Frame.leaf {log : Term n}
    (old : Proof Δ (valid N p s log y g x c)) (stop : Proof Δ (Cert.terminalTag f)) :
    Proof Δ (valid N p s log v f x (node (header f x v (pointer c)) .zero .zero)) :=
  RebuildRows.terminal F.same F.numbers old stop (fun h => (F.under _).move h)

end ShiftLink
end ProofTree.Path.Retain.Related.NumberFormula
end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
