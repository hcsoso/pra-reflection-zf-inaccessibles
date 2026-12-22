import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineWidthStep
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open Program Stopping PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open ClaimCode.Path.ArithmeticRead (direct directValid)
open TreeScan.Travel.Agreement
open Script.Scan (nonzeroTerm liveEq)
open Template (Row pairMove)
open Transfer Aux Aux.Replay
open Safe
open ScannerCode (fixedP)
open RootCut (four)
set_option maxRecDepth 9000
set_option maxHeartbeats 90000
set_option pp.maxSteps 120
namespace Carry
variable {Γ : List (Formula 2)} {W G X Y Z U A B C : Term 2}

open TreeScan Lowering

open PathFold.Packed
open PRA.Specialize
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {n m : Nat} {Δ : List (Formula n)} {w g a b c i d t p x y j : Term n}

open TupleCode (first rest blocks)
open Sequence (state before prepared)
def member (x c : Term n) :=
  Pattern.form (direct (Scan.slots x c)) (present (.var 1) (rendered (.var 0)))

theorem subMember (σ : Fin n → Term m) :
    (member x c).subst σ = member (x.subst σ) (c.subst σ) := by
  rw [member,Rename.plain,slotsSub]
  rfl

def moveMember (p : Proof Δ (.eq x a)) (q : Proof Δ (.eq c b)) :
    Proof Δ (.eq (member x c) (member a b)) :=
  formMove (v := Scan.slots x c) (z := Scan.slots a b)
    (fun j => Fin.cases p (Fin.cases q (fun i => Fin.elim0 i)) j) _

theorem memberEq (v : Fin m → Term n) (a b : Term m) :
    member (Pattern.expr v a) (Pattern.expr v b) =
      Pattern.form (direct v) (present b (rendered a)) := by
  let l := Term.binary .contextMember (.var (n := 2) 1) (rendered (.var 0))
  let z := Scan.slots (Pattern.expr v a) (Pattern.expr v b)
  change equals (Pattern.expr z l) (Pattern.expr z .one) = _
  unfold z
  rw [exprPair,exprPair,Term.subst_one]
  simp only [l,rendered,Term.subst_binary,Term.subst_unary]
  rfl

def frameAt (i b : Term n) :=
  Pattern.expr (Scan.slots i b) (TupleCode.frame (.var 0) (.var 1))

theorem frameMember (i b c : Term n) : member (frameAt i b) c = binder i b c := by
  let v := four i b c i
  let y := TupleCode.frame (.var (n := 4) 0) (.var 1)
  have e : Pattern.expr v y = frameAt i b := by
    let σ := Scan.slots (.var (n := 4) 0) (.var 1)
    let l := TupleCode.frame (.var (n := 2) 0) (.var 1)
    have h : l.subst σ = y := by
      simp only [l,y,TupleCode.frame,Script.Counter.block,TreeScan.existsCode,sourceJoin,joinCode,tagTerm,
        Pattern.substNum,Term.subst_binary,Term.subst_unary]
      rfl
    rw [← h,plugged]
    unfold frameAt
    congr 1
    funext j
    refine Fin.cases ?_ (Fin.cases ?_ (fun k => Fin.elim0 k)) j <;> rfl
  rw [← e]
  exact memberEq v y (.var 2)

def remaining (d b j : Term n) := Term.binary blocks (.binary .sub d j) b
def current (d b c j : Term n) := TupleCode.ctx (state d b c j)
def position (d b c j : Term n) := member (remaining d b j) (current d b c j)

def layerEq (h : Proof Δ (before d b c j)) (lt : Proof Δ (Internal.lower d (.unary .succ j))) :
    let z := state d b c j
    Proof Δ (.eq (remaining d b j) (frameAt (TupleCode.input z) (TupleCode.body z))) := by
  let z := state d b c j
  let r := Term.binary .sub d (.unary .succ j)
  have e := h.conjLeft.eqTrans (posDiff lt)
  have y := mapTwo blocks ((mapOne .pred e).eqTrans (predSucc r)) h.conjRight.conjLeft
  have v : Vector.Equal Δ (Scan.slots (cons .zero (.unary .succ r)) (.binary blocks r b))
      (Scan.slots (TupleCode.input z) (TupleCode.body z)) :=
    fun j => Fin.cases (mapTwo .nodeCode (.refl _) e.symmEq) (Fin.cases y.symmEq (fun k => Fin.elim0 k)) j
  exact (mapTwo blocks (posDiff lt) (.refl _)).eqTrans ((Matrix.stepEq r b).eqTrans
    ((Matrix.layerEq _ _).eqTrans (exprMove v _)))

def getBinder (h : Proof Δ (before d b c j)) (lt : Proof Δ (Internal.lower d (.unary .succ j)))
    (p : Row Δ w g (position d b c j)) :
    let z := state d b c j
    Row Δ w g (binder (TupleCode.input z) (TupleCode.body z) (TupleCode.ctx z)) := by
  intro z
  rw [← frameMember]
  exact p.cast (moveMember (layerEq h lt) (.refl _))

def inside (env : Proof Δ (envOk w g)) (hi : Proof Δ (expression w i))
    (hb : Proof Δ (expression w b)) (hc : Proof Δ (expression w c)) :
    Row Δ w g (member b (TupleCode.build i b c)) := by
  let v := four i b c i
  have ok : ∀ j, Proof Δ (expression w (v j)) :=
    Fin.cases hi (Fin.cases hb (Fin.cases hc (Fin.cases hi (fun j => Fin.elim0 j))))
  let t := Tuple.extendCtx (.var (n := 4) 0) (.var 1) (.var 2)
  have h : Proof [] (present t (rendered (.var 1))) := presentTail _ (presentTail _ (presentHead _ _))
  exact (congrArg (Row Δ w g) (memberEq v (.var 1) t)).mpr
    (Template.Standard.applyFixed (directValid ok) (ClaimCode.Path.fromEnv env) h)

def advanceCtx (d b c j : Term n) :
    let z := state d b c j
    Proof Δ (.eq (current d b c (.unary .succ j))
      (TupleCode.build (TupleCode.input z) (TupleCode.body z) (TupleCode.ctx z))) :=
  Sequence.headEq (Sequence.restEq (Sequence.restEq (Sequence.desc _ _ _ _)))

def nextPosition (env : Proof Δ (envOk (.unary .succ d) g))
    (ready : Proof Δ (Sequence.prepared d b c)) (lt : Proof Δ (Internal.lower d (.unary .succ j))) :
    Row Δ (.unary .succ d) g (position d b c (.unary .succ j)) := by
  let h := ((Sequence.pass d b c j).impElim ready).impElim (withinPrev lt)
  let y := inside env (Sequence.advanceInput h lt) (Sequence.advanceBody ready h lt) h.conjRight.conjRight
  let e := mapTwo blocks ((mapOne .pred h.conjLeft).eqTrans (subSucc d j).symmEq) h.conjRight.conjLeft
  exact y.cast (moveMember e (advanceCtx _ _ _ _).symmEq)

end Carry
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
