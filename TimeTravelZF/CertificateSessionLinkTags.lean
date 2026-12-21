import TimeTravelZF.CertificateSessionCollectLog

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

namespace TagRun
open Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded


open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
open TreeScan.Travel.Agreement.ProofTree.Depth
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller renaming strategy → taggedPolicy, saved → taggedSaved, run → taggedRun
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels renaming stepCode → labelStep, next → taggedNext, labelAt → tagAt
variable {init : Program 1} {emit decide : Program 3} {x y l u : Term n}

open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming action → taggedAction, now → taggedNow, reg → taggedReg

open Inputs.Archive.Links.Cert.Vault.Special.Mixed (selectZero)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData)
open Dynamic.Landing renaming ticket → tagTicket


open TagChoice (pairOrder)
open Deduction.Permanent.Merge History.Generate.Command

open Inputs.Archive.Links.Cert.Vault.Special.Mixed (selectLive)
open Inputs.Archive.Links.Cert.Vault.Special.Support.Check.Origin (label)
open TagChoice (callOrder)
variable {v q h t : Term n}
def insertUpdate (v s : Term n)
    (e : Proof Δ (.eq l h))
    (cmd : Proof Δ (.eq z (Batch.Mixed.requestInsert x)))
    (tag : Proof Δ (.eq (safeLabel y) t)) :
    Proof Δ (.eq (BankTrace.RowAnchor.updated l v s z y) (padLabels (Travel.snoc h t) 2)) := by
  have live : Proof Δ (Script.Scan.nonzeroTerm (fst z)) :=
    .impIntro (.impElim (.succNotZero _) ((PRA.under _ (leftField cmd)).symmEq.eqTrans assumeEq))
  have first := (mapOne .pred (leftField cmd)).eqTrans (predSucc .zero)
  have added := mapTwo Arithmetic.Program.Batch.extend (mapTwo .nodeCode tag (Proof.refl .zero)) e
  exact (selectLive _ _ live).eqTrans ((selectZero _ _ first).eqTrans
    (mapTwo Arithmetic.Program.Batch.extend (.refl _)
      (mapTwo Arithmetic.Program.Batch.extend (.refl _) added)))

def startLabels (σ : Fin 11 → Term n) :=
  let v := σ 0
  let s := σ 1
  let l := σ 2
  let h := σ 3
  let z := σ 4
  let x := σ 5
  let q := σ 6
  let t := σ 7
  let u := σ 8
  let w := σ 9
  let c := σ 10
  let new := BankTrace.RowAnchor.updated l v s z (fst (snd (snd (snd q))))
  Formula.imp (.eq l h) (.imp (.eq z (Batch.Mixed.requestInsert x))
    (.conj (.imp (.eq q (Shelf.Fresh.Dispatch.tagged 10 (Travel.pair x (Travel.pair t (data w c u)))))
      (.eq new (padLabels (Travel.snoc h (label c (Env.obj w))) 2)))
      (.imp (.eq q (Shelf.Fresh.Dispatch.tagged 10 (Travel.pair x (Travel.pair t (Travel.pair .zero u)))))
        (.eq new (padLabels (Travel.snoc h .zero) 2)))))

def startProof (σ : Fin 11 → Term n) : Proof [] (startLabels σ) := by
  refine .impIntro (.impIntro (.conjIntro (.impIntro ?_) (.impIntro ?_)))
  · exact insertUpdate _ _ (.logical (.premise (.succ (.succ .zero))))
      (.logical (.premise (.succ .zero))) (originLabel
        (leftField (rightField (rightField (rightField (Proof.logical (.premise .zero)))))))
  · exact insertUpdate _ _ (.logical (.premise (.succ (.succ .zero))))
      (.logical (.premise (.succ .zero))) (selectZero _ _
        (leftField (rightField (rightField (rightField (Proof.logical (.premise .zero)))))))

def endLabels (k : Nat) (σ : Fin 6 → Term n) :=
  let v := σ 0
  let s := σ 1
  let l := σ 2
  let z := σ 3
  let t := σ 4
  let y := σ 5
  Formula.imp (.eq z (callOrder k v t))
    (.imp (.eq (Generate.decode s).log (Generate.decode v).log)
      (.eq (BankTrace.RowAnchor.updated l v s z y) l))

def endProof (k : Nat) (σ : Fin 6 → Term n) : Proof [] (endLabels k σ) := by
  let Γ := [Formula.eq (Generate.decode (σ 1)).log (Generate.decode (σ 0)).log,
    Formula.eq (σ 3) (callOrder k (σ 0) (σ 4))]
  have cmd : Proof Γ (.eq (σ 3) (callOrder k (σ 0) (σ 4))) := .logical (.premise (.succ .zero))
  have page : Proof Γ (.eq (Generate.decode (σ 1)).log (Generate.decode (σ 0)).log) :=
    .logical (.premise .zero)
  exact .impIntro (.impIntro (((selectZero _ _ (leftField cmd)).eqTrans
    (selectZero _ _ (leftField (rightField cmd)))).eqTrans
      (Labels.fixed _ (mapOne Lists.size page))))

set_option linter.unusedSimpArgs false in
def startAt (bound : Slot.formulaPeak (startLabels Term.var) < slot.arity)
    (σ : Fin 11 → Term n) : Procedure slot Δ (startLabels σ) := by
  have eq : (startLabels Term.var).subst σ = startLabels σ := by
    simp only [startLabels,Formula.subst,updateSub,padLabels,Travel.snoc,TreeScan.push,
      Batch.Mixed.requestInsert,Block.beginLink,Shelf.Fresh.Dispatch.tagged,Labels.data,Inputs.Archive.Links.Cert.Vault.Special.Support.Check.Origin.label,Env.obj,tagTerm,
      Travel.pair,fst,snd,numberSubst,Term.subst_zero,Term.subst_one,Term.subst_binary,
      Term.subst_ternary,Term.subst_unary,Term.subst]
    all_goals rfl
  rw [← eq]
  exact .fixed σ (startProof Term.var) bound

set_option linter.unusedSimpArgs false in
def endAt (bound : Slot.formulaPeak (endLabels k Term.var) < slot.arity)
    (σ : Fin 6 → Term n) : Procedure slot Δ (endLabels k σ) := by
  have eq : (endLabels k Term.var).subst σ = endLabels k σ := by
    simp only [endLabels,Formula.subst,updateSub,callOrder,Batch.Mixed.original,Batch.Mixed.delegate,
      Batch.ordinary,Travel.pair,Generate.decode,fst,snd,Term.subst_zero,Term.subst_one,
      Term.subst_binary,Term.subst_ternary,Term.subst_unary,Term.subst]
    all_goals rfl
  rw [← eq]
  exact .fixed σ (endProof k Term.var) bound

def pairLabels (k : Nat) (σ : Fin 7 → Term n) :=
  let g := σ 0
  let v := σ 1
  let s := σ 2
  let z := σ 3
  let l := σ 4
  let y := σ 5
  let labels := σ 6
  let src := Generate.decode v
  let dst := Generate.decode s
  Formula.imp (.eq z (pairOrder v))
    (.imp (.eq dst.log (Insertion.roofs k (History.header g) src).log)
      (.imp (.eq l labels) (.eq (BankTrace.RowAnchor.updated l v s z y) (padLabels labels 2))))

def pairProof (k : Nat) (σ : Fin 7 → Term n) : Proof [] (pairLabels k σ) := by
  let g := σ 0
  let v := σ 1
  let s := σ 2
  let z := σ 3
  let l := σ 4
  let y := σ 5
  let labels := σ 6
  let src := Generate.decode v
  let dst := Generate.decode s
  let N := (History.header g).budget
  let b := Command.debit src.board
  let Γ := [Formula.eq l labels,
    Formula.eq dst.log (Insertion.roofs k (History.header g) src).log, Formula.eq z (pairOrder v)]
  have tape : Proof Γ (.eq l labels) := .logical (.premise .zero)
  have page : Proof Γ (.eq dst.log (Insertion.roofs k (History.header g) src).log) :=
    .logical (.premise (.succ .zero))
  have cmd : Proof Γ (.eq z (pairOrder v)) := .logical (.premise (.succ (.succ .zero)))
  have e := Target.appendSize (Δ := Γ) src.log b
  have f := (Target.appendSize (Series.logAt k N src.log b .zero 1)
    (Series.body k N src.log b .zero 1)).eqTrans (mapOne .succ e)
  have clockEq := (mapOne Lists.size page).eqTrans f
  have padded := mapTwo Arithmetic.Program.Batch.extend (.refl (TreeScan.push .zero .zero))
    (mapTwo Arithmetic.Program.Batch.extend (.refl (TreeScan.push .zero .zero)) tape)
  refine .impIntro (.impIntro (.impIntro ?_))
  exact ((selectZero _ _ (leftField cmd)).eqTrans
    (selectZero _ _ (leftField (rightField cmd)))).eqTrans
      ((Labels.double l clockEq).eqTrans padded)

set_option linter.unusedSimpArgs false in
theorem pairLabelsSub (k : Nat) (σ : Fin 7 → Term n) :
    (pairLabels k Term.var).subst σ = pairLabels k σ := by
  simp only [pairLabels,Formula.subst,updateSub,padLabels,Travel.snoc,TreeScan.push,Travel.size,
    Ordinary.bump,pairOrder,Batch.Mixed.original,Batch.Mixed.delegate,Batch.ordinary,issuePair,
    Command.ticket,nine,parts,charge,Command.pointer,companions,controls,Travel.pair,Generate.decode,
    History.header,fst,snd,Insertion.roofs,History.pairRow,History.seriesSubst,chargedBody,Target.body,Target.pair,
    numberSubst,Term.subst_zero,Term.subst_one,Term.subst_binary,Term.subst_ternary,
    Term.subst_unary,Term.subst]
  all_goals rfl

def pairAt (bound : Slot.formulaPeak (pairLabels k Term.var) < slot.arity)
    (σ : Fin 7 → Term n) : Procedure slot Δ (pairLabels k σ) := by
  rw [← pairLabelsSub]
  exact .fixed σ (pairProof k Term.var) bound

end TagRun
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
