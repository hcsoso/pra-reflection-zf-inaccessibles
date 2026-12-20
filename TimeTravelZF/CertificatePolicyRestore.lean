import TimeTravelZF.CertificatePolicyPrice

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Arithmetic Arithmetic.Program PRLogic Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
variable {n m k : Nat} {Δ : List (Formula n)} {b g c a idx : Term n} {pol : Program 3}

open Deduction Deduction.Permanent Deduction.Permanent.Merge.Reserve
open History History.Generate Launch.BankSeed.Numerals
open PRA PRA.Specialize TreeScan TreeScan.Travel.Grid Stopping
variable {s r z : Term n} {slot : Slot 2}
set_option maxHeartbeats 4000000

open Inaccessible.Induction.Transfer.Funded
open Travel.Funding (depth demand required)
open Theory.Compile (asserted)
open Script.Scan
variable {M : Model} {p data : Term n}

variable {src : Row n} {labels extra u : Term n}

def restore (k : Nat) (c b p : Term n) (src : Row n) (labels extra u : Term n) :=
  let y := Launch.root k c p
  let g := Launch.root k b (Restart.payload p src labels extra)
  Formula.imp (.eq b c) (.imp (.eq u (.unary (firstRow k) g))
    (.imp (available k (History.header y) src labels)
      (.conj (matchesRow (Generate.decode u) src)
        (.conj (accepted k g) (.conj (.eq (tagCode g) labels) (.eq (fst g) (fst y)))))))

def restoreProof (k : Nat) (c b p : Term n) (src : Row n) (labels extra u : Term n) :
    Proof [] (restore k c b p src labels extra u) := by
  let y := Launch.root k c p
  let g := Launch.root k b (Restart.payload p src labels extra)
  let Γ := [available k (History.header y) src labels,Formula.eq u (.unary (firstRow k) g),Formula.eq b c]
  have h : Proof Γ (available k (History.header y) src labels) := .logical (.premise .zero)
  have r : Proof Γ (.eq u (.unary (firstRow k) g)) := .logical (.premise (.succ .zero))
  have price : Proof Γ (.eq b c) := .logical (.premise (.succ (.succ .zero)))
  have cost := (coverEq (Δ := Γ) k c).symmEq.eqTrans
    ((mapOne _ price.symmEq).eqTrans (coverEq k b))
  have header := (sameInput k c p .zero).eqTrans (cost.eqTrans
    (sameInput k b .zero (Restart.payload p src labels extra)))
  have good : Proof Γ (available k (History.header g) src labels) :=
    .conjIntro (Restart.switch header (.conjLeft h)) (.conjRight h)
  have eq := (Launch.readRoot (Δ := Γ) k b (Restart.payload p src labels extra)).data
  have word : Proof Γ (.eq (rowCode g) (Generate.encode src)) := leftField (rightField eq)
  have tags : Proof Γ (.eq (tagCode g) labels) := leftField (rightField (rightField eq))
  have checked : Proof Γ (accepted k g) :=
    (Restart.reflect k g).give (Restart.transport (Generate.decodeEq word) tags good)
  let pol := Program.zero 3
  have pos := r.eqTrans (recBase g (firstRow k) (Batch.Mixed.tick k pol)).symmEq
  have aligned := Generate.decodeEq (pos.eqTrans ((startRow pol checked).eqTrans word))
  exact .impIntro (.impIntro (.impIntro (.conjIntro aligned
    (.conjIntro checked (.conjIntro tags header.symmEq)))))

theorem availableSub (f : Fin n → Term m) (k : Nat) (g : Term n) (src : Row n) (labels : Term n) :
    (available k (History.header g) src labels).subst f =
      available k (History.header (g.subst f)) (subRow f src) (labels.subst f) := by
  simp only [available,Formula.subst,subReady,subHeader,subRow,History.header]
  subst_formulas TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed.physical TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed.BankOnly.holds TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Zone.substState History.dots0
    History.graph0 History.marks0 History.fuel0 History.pin0 chargedBody fst snd

theorem restoreSub (f : Fin n → Term m) (k : Nat) (c b p : Term n) (src : Row n)
    (labels extra u : Term n) :
    (restore k c b p src labels extra u).subst f =
      restore k (c.subst f) (b.subst f) (p.subst f) (subRow f src)
        (labels.subst f) (extra.subst f) (u.subst f) := by
  simp only [restore,Formula.subst,availableSub,matchesRow,Generate.decode,accepted,tagCode,
    parcel,Restart.payload,Generate.encode,subRow,rootSub,Travel.pair,fst,snd,Term.subst_one,
    Term.subst_binary,Term.subst_unary]

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
