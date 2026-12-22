import TimeTravelZF.CertificateSessionGraphReserveDraw
import TimeTravelZF.CertificateSessionCollectionItemsLaw

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.GraphReserve

open Arithmetic PRLogic Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel TreeScan.Travel.Agreement
open Inaccessible.Deduction.Permanent Inaccessible.Deduction.Permanent.Merge.Reserve
open History History.Generate.Command Launch.BankSeed.Numerals.Batch.Supply
open Travel.Birth (boundedEdge)
open ProofTree.Depth.Ledger.Facts (pt)
open Arithmetic.Program PRA Script.Scan
open Inaccessible.Deduction
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.IndexedPair renaming result → indexedData
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Geometry renaming holds → geometryAt, subHolds → geoSub
open Inaccessible.Deduction.Target (savedPage)
open Replay Replay.SetReply Replay.SetReply.Ticket
open Collect
open Arithmetic.Certificate.Parameter
open Collect.Shared.Reentry
variable {n k : Nat} {Δ : List (Formula n)} {v m s w x j g : Term n}
set_option pp.maxSteps 235
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

def firstLaw (k : Nat) (σ : Fin 5 → Term n) :=
  let g := σ 0
  let v := σ 1
  let m := σ 2
  let w := σ 3
  let x := σ 4
  Formula.imp (domain k (Generate.decode v).board w)
    (.imp (Env.live (width k (Generate.decode v).board) (Env.obj (Env.extended false w x)))
    (.imp (indexedData k g v m (pt w .one))
    (.imp (geometryAt k v) (.imp (geometryAt k m)
      (allocated k (header g).budget v m w x)))))

def firstProof (k : Nat) : Proof [] (firstLaw k Term.var) := by
  refine .impIntro (.impIntro (.impIntro (.impIntro (.impIntro ?_))))
  exact allocate (k := k) (g := .var 0) (v := .var 1) (m := .var 2) (w := .var 3) (x := .var 4)
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))

set_option linter.unusedSimpArgs false in
theorem firstSub (k : Nat) (σ : Fin 5 → Term n) :
    (firstLaw k Term.var).subst σ = firstLaw k σ := by
  simp only [firstLaw,Formula.subst,geoSub,CollectionItems.subPair,Term.subst]
  (subst_formulas domain Env.live pt allocated)
  all_goals simp only [Generate.decode,History.header,fst,snd,Term.subst_unary,Term.subst,
    firstPage,Series.handle,History.seriesSubst,debit,chargedBody,Target.body,Target.pair,
    controls,Command.pointer,parts,companions,charge,Travel.pair,pt,Env.get,Env.obj,Term.subst_binary,
    Term.subst_one,Term.subst_zero,Term.subst_ternary,Series.stage,Series.flag,afterBirth,enlarged,Permanent.glue,
    Permanent.arrows,Target.savedPage,Target.board,Permanent.tag,Source.cell,addMove,Action.tag,
    Permanent.roof,roofLabel,Travel.size,width]
  all_goals rfl

def finalLaw (k : Nat) (σ : Fin 6 → Term n) :=
  let g := σ 0
  let v := σ 1
  let m := σ 2
  let s := σ 3
  let w := σ 4
  let x := σ 5
  let src := Generate.decode v
  let mid := Generate.decode m
  let N := (header g).budget
  let q := Series.handle k N src.log (debit src.board) (pt w .one) 1
  let y := Env.extended false (Env.extended false w x) q
  Formula.imp (indexedData k g m s .zero) (.imp (geometryAt k s)
    (.imp (.eq (Command.pointer mid.board) .zero) (.imp (allocated k N v m w x)
    (.conj (pairEvidence k N mid (Generate.decode s))
      (.conj (Env.live (width k (debit mid.board)) (Env.obj y))
        (Collect.reserve k N (firstPage k N mid) y))))))

def finalProof (k : Nat) : Proof [] (finalLaw k Term.var) := by
  refine .impIntro (.impIntro (.impIntro (.impIntro ?_)))
  exact complete (k := k) (g := .var 0) (v := .var 1) (m := .var 2) (s := .var 3)
    (w := .var 4) (x := .var 5)
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))

set_option linter.unusedSimpArgs false in
theorem finalSub (k : Nat) (σ : Fin 6 → Term n) :
    (finalLaw k Term.var).subst σ = finalLaw k σ := by
  simp only [finalLaw,Formula.subst,geoSub,CollectionItems.subPair,Term.subst,Term.subst_zero]
  (subst_formulas allocated pairEvidence Env.live Collect.reserve)
  all_goals simp only [Generate.decode,History.header,fst,snd,Term.subst_unary,Term.subst,
    firstPage,Series.handle,History.seriesSubst,debit,chargedBody,Target.body,Target.pair,
    controls,Command.pointer,parts,companions,charge,Travel.pair,pt,Env.get,Env.obj,Term.subst_binary,
    Term.subst_one,Term.subst_zero,Term.subst_ternary,Series.stage,Series.flag,afterBirth,enlarged,Permanent.glue,
    Permanent.arrows,Target.savedPage,Target.board,Permanent.tag,Source.cell,addMove,Action.tag,
    Permanent.roof,roofLabel,Travel.size,width]
  all_goals rfl

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.GraphReserve
