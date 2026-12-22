import TimeTravelZF.CertificateSessionHistoryStartDirect

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.Bridge
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan Script.Scan
open Slot (compiled peak termPeak formulaPeak)
open ScannerCode (fixedP)
variable {n m : Nat} {Δ : List (Formula n)} {S T : Slot n}
variable {p q : Program 3} {z : Term n}
set_option maxHeartbeats 1500000
set_option pp.maxSteps 310

open Template (pairMove)
open Pattern (Slots)
variable {x g : Term m}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer renaming restriction → restrictionOf
open Inaccessible.Induction.Provenance

open ScanTable.FixedLookup.NumberGate.LiteralPass (remainingThree)

structure LaunchFits (S : Slot n) : Prop where
  inst : peak TreeScan.Inst.rule < S.arity
  split : peak splitRule < S.arity
  clash : peak clashRule < S.arity

def threeEq (σ : Slots n m) (u : Term m)
    (s : NodeFits S (Slot.registerNode u) (Slot.registerContext u))
    (t : NodeFits T (Slot.registerNode u) (Slot.registerContext u))
    (hs : LaunchFits S) (ht : LaunchFits T)
    (e : Proof Δ (.eq (S.code p) (T.code q))) :
    Proof Δ (.eq (S.form σ (remainingThree p u)) (T.form σ (remainingThree q u))) := by
  have rule (a : Program 3) (h : peak a < S.arity) (k : peak a < T.arity) :=
    enabledEq (a := a) (b := a) (p := p) (q := q) σ s t
      ((S.unaffected a h).symmEq.eqTrans (T.unaffected a k)) e
  exact sameConj σ (sameNot σ (rule TreeScan.Inst.rule hs.inst ht.inst))
    (sameConj σ (sameNot σ (rule splitRule hs.split ht.split))
      (sameNot σ (rule clashRule hs.clash ht.clash)))

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.Bridge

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

structure DirectRoom (k : Nat) (s : Slot 2) : Prop where
  launch : Session.Final.LaunchRoom k s
  peaks : LaunchFits s

def directCapacity (k : Nat) : Capacity (DirectRoom k) := by derive_capacity

def directLast (room : Session.Final.LaunchRoom D.k slot)
    (B : Formula m) (x y z : Term m) :
    Procedure slot (lastContext D B x y z)
      (.imp (remainingThree D.scanner (.var 0)).neg
        (lateIdle D (rise (rise x)) (rise (rise y)) (.var 0)).neg) := by
  have reg := slot.readFinal D room.geometry.wide (rise x) (rise y)
    (Ξ := lastContext D B x y z) (.logical (.premise .zero))
  refine .impElim (.impIntro (.impIntro (.impIntro ?_))) reg.conjLeft
  exact .impElim (.logical (.premise (.succ .zero)))
    (Session.Final.noDirect (D := D) room (rise (rise x)) (rise (rise y)) (.var 0)
      (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise .zero)))

def startFromThree (room : DirectRoom D.k slot)
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (B : Formula m) (x y z : Term m) (t : Slot 2) (q : Program 3)
    (hs : NodeFits slot (registerNode (.var (n := m+2) 0)) (registerContext (.var 0)))
    (ht : NodeFits t (registerNode (.var (n := m+2) 0)) (registerContext (.var 0)))
    (fit : LaunchFits t) (e : Proof Δ (.eq (slot.code D.scanner) (t.code q)))
    (fired :
      let H := slot.trialScope D ok v G B x y z
      HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ (.unary .succ w))
        (cons (slot.form (extend (extend σ)) (Register.last (occurrences D (rise x) (rise y))))
          (H.up.tail 0))
        (t.form (extend (extend σ)) (remainingThree q (.var 0)).neg)) :
    let H := slot.trialScope D ok v G B x y z
    HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ (.unary .succ w))
      (cons (slot.form (extend (extend σ)) (Register.last (occurrences D (rise x) (rise y))))
        (H.up.tail 0))
      (slot.form (extend (extend σ))
        (lateIdle D (rise (rise x)) (rise (rise y)) (.var 0)).neg) := by
  let τ := extend (extend σ)
  have same := sameNot τ (threeEq τ (.var 0) hs ht room.peaks fit e)
  exact HistoryRow.apply (slot.underLast D ok v G B x y z
    (slot.directLast D room.launch B x y z)) (fired.cast same.symmEq)

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
