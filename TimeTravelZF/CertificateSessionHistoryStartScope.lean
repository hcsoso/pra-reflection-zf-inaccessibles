import TimeTravelZF.CertificateSessionHistoryStartBridge

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (Slots extend)
open Template
open Template.Standard (Admissible Populated)
open Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded Dynamic
open Session.Final (lateIdle)
open TreeScan Inaccessible.Deduction.Permanent.Merge.Reserve
open History.Generate
variable {m : Nat} {Δ : List (Formula 2)} {w : Term 2} {σ : Slots 2 m}
variable (slot : Slot 2) (D : Session) {G : Ambient Δ w}
set_option maxHeartbeats 4000000

open ScanTable.FixedLookup.NumberGate.LiteralPass (remainingThree)
open ScanTable.Bridge (NodeFits LaunchFits sameNot threeEq)

open ScanTable.Bridge (source DirectFits sourceEq)
open ScanTable.FixedLookup (noSets directSets)
open ScanTable.FixedLookup.NumberGate (truthAt truthRule registeredTruth)

def stalled (B : Formula m) (x y z : Term m) :=
  lateIdle D (rise (rise x)) (rise (rise y)) (.var 0) :: lastContext D B x y z

def stalledScope (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (B : Formula m) (x y z : Term m) :=
  slot.stack ok v.up.up G.up.up (stalled D B x y z)

def stallRow (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (B : Formula m) (x y z : Term m) {A : Formula (m+2)}
    (h : Procedure slot (stalled D B x y z) A) :
    HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ (.unary .succ w))
      ((slot.stalledScope D ok v G B x y z).tail 0) (slot.form (extend (extend σ)) A) := by
  unfold stalledScope
  rw [slot.stackEq]
  exact Row.history (h.run ok v.up.up G.up.up) _

def launchAfterStall (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (B : Formula m) (x y z : Term m)
    (h : HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ (.unary .succ w))
      ((slot.stalledScope D ok v G B x y z).tail 0) bottom) :
    let H := slot.trialScope D ok v G B x y z
    HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ (.unary .succ w))
      (cons (slot.form (extend (extend σ)) (Register.last (occurrences D (rise x) (rise y))))
        (H.up.tail 0))
      (slot.form (extend (extend σ))
        (lateIdle D (rise (rise x)) (rise (rise y)) (.var 0)).neg) := by
  let H := slot.trialScope D ok v G B x y z
  let Γ := trial D B x y z
  have e := (slot.binders ok).shift (m := m+1) (w := .unary .succ w)
    (e := (show slot.language.E (m+1) from extend σ))
    (show (slot.scope ok).Valid (m := m+1) (extend σ) (.unary .succ w) from v.up) G.up Γ
  rw [← slot.stackEq ok v.up G.up Γ] at e
  have tail := e.eqTrans (H.shift 0)
  unfold stalledScope at h
  rw [slot.stackEq] at h
  exact (h.context (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) tail))).discharge

structure StallRoom (k i : Nat) (s : Slot 2) : Prop where
  direct : DirectRoom k s
  node : DirectFits s (registerNode (.var (n := i+2) 0)) (registerContext (.var 0))
  sets : formulaPeak (noSets (.var (n := i+2) 0)) < s.arity
  truth : formulaPeak (truthAt (.var (n := i+2) 0)) < s.arity
  truthLaw : formulaPeak (truthRule k Term.var) < s.arity

structure ReaderFits (i : Nat) (s : Slot 2) : Prop where
  node : DirectFits s (registerNode (.var (n := i+2) 0)) (registerContext (.var 0))
  peaks : LaunchFits s
  sets : formulaPeak (noSets (.var (n := i+2) 0)) < s.arity
  truth : formulaPeak (truthAt (.var (n := i+2) 0)) < s.arity

def stallCapacity (k i : Nat) : Capacity (StallRoom k i) := by derive_capacity
def readerFitsCapacity (i : Nat) : Capacity (ReaderFits i) := by derive_capacity

def launchLaw (q : Program 3) (u : Term m) (A : Formula m) :=
  Formula.imp (source q u) (.imp (noSets u) (.imp (truthAt u) (.imp (remainingThree q u) A)))

def stallRead (room : Session.SessionRoom D.k slot) (cap : StallRoom D.k m slot)
    {raw admission : Program 1} (gate : D.site = Mode.Screen.site D.k raw admission)
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (B : Formula m) (x y z : Term m) (t : Slot 2) (good : t.Good Δ)
    (fit : ReaderFits m t) (q : Program 3) (e : Proof Δ (.eq (slot.code D.scanner) (t.code q)))
    {A : Formula (m+2)} (law : Procedure t [] (launchLaw q (.var 0) A)) :
    HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ (.unary .succ w))
      ((slot.stalledScope D ok v G B x y z).tail 0) (t.form (extend (extend σ)) A) := by
  let a := rise (rise x)
  let tab := rise (rise y)
  let u : Term (m+2) := .var 0
  let τ := extend (extend σ)
  let U := slot.stalledScope D ok v G B x y z
  have gt := room.sets.wide
  have fin := slot.readFinal D gt (rise x) (rise y)
    (Ξ := stalled D B x y z) (.logical (.premise (.succ .zero)))
  have site := fin.conjLeft.conjRight.conjRight.conjLeft
  have proved := site.conjRight.conjRight.conjRight.conjRight.conjRight.conjRight
  have src : Procedure slot (stalled D B x y z) (source D.scanner u) :=
    join gt (Session.directDisabled room a tab u fin)
      (ScanTable.root cap.direct.launch.transfer.scan proved)
  have sets := directSets room (Session.directUnavailable room gate a tab u fin)
  have truth := registeredTruth D a tab u gt cap.truthLaw fin.conjLeft
  have direct := Session.Final.noDirect (D := D) cap.direct.launch a tab u
    fin.conjLeft (.logical (.premise .zero))
  have sourceMatch := sourceEq τ u cap.node fit.node e
  have setMatch := (slot.staticForm (Δ := Δ) τ (noSets u) cap.sets).symmEq.eqTrans
    (t.staticForm τ (noSets u) fit.sets)
  have truthMatch := (slot.staticForm (Δ := Δ) τ (truthAt u) cap.truth).symmEq.eqTrans
    (t.staticForm τ (truthAt u) fit.truth)
  have directMatch := threeEq τ u cap.node.tests fit.node.tests cap.direct.peaks fit.peaks e
  have p := Row.history (law.run good v.up.up U) (Inaccessible.Induction.language D.k)
  exact HistoryRow.apply (HistoryRow.apply (HistoryRow.apply (HistoryRow.apply p
    ((slot.stallRow D ok v G B x y z src).cast sourceMatch))
    ((slot.stallRow D ok v G B x y z sets).cast setMatch))
    ((slot.stallRow D ok v G B x y z truth).cast truthMatch))
    ((slot.stallRow D ok v G B x y z direct).cast directMatch)

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
