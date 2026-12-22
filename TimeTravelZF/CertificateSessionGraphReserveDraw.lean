import TimeTravelZF.CertificateSessionGraphReserveBase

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
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Geometry renaming holds → geometryAt
open Inaccessible.Deduction.Target (savedPage)
open Replay Replay.SetReply Replay.SetReply.Ticket
open Collect
variable {n k : Nat} {Δ : List (Formula n)} {v m s w x j g : Term n}
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

def ordered (h : Proof Δ (geometryAt k v)) :
    Proof Δ (Region.board k (Generate.decode v).board) :=
  .conjLeft (.conjLeft (.conjRight (.conjRight (.conjLeft h))))

def draw (step : Proof Δ (indexedData k g v m j))
    (inside : Proof Δ (Frame.inside k (Generate.decode v).board x j))
    (geo : Proof Δ (geometryAt k m)) :
    let src := Generate.decode v
    let dst := Generate.decode m
    let N := (header g).budget
    let b := debit src.board
    let q := Series.handle k N src.log b j 1
    Proof Δ (.conj (reservePair k N dst.board x j (width k b) q (size src.log))
      (boundedEdge (snapshot k dst.log dst.board) q j)) := by
  let src := Generate.decode v
  let dst := Generate.decode m
  let N := (header g).budget
  let b := debit src.board
  let u := Series.body k N src.log b j 1
  let p := savedPage src.log b
  let r := width k b
  let q := width k u
  let e := Term.binary (Machine.upperEdges k) u j
  have log := Proof.conjLeft step
  have board := Proof.conjLeft (Proof.conjRight step)
  have link := ChoiceBatch.unpack (ChoiceBatch.register k N src.log b j 0 log board)
  have paid := Frame.atDebit inside
  have hj := Proof.conjLeft paid
  have hx := Proof.conjLeft (Proof.conjRight paid)
  have mid := Permanent.intermediate N src.log hj hx (.conjRight (.conjRight paid))
  have hr : Proof Δ (inBoard k u r) :=
    replaceBound (Series.next k N src.log b j 0).symmEq (.refl _) (withinSelf _)
  have ha : Proof Δ (inBoard k u x) := extendBound (withinPrev hr) hx
  have edge := Permanent.preserve N p (Series.flag 1) j .one e ha hr (.conjLeft (.conjRight mid))
  have up := Permanent.newBelow N p u (Series.flag 1) .one e hj (withinSelf j)
  have eq := mapOne .rightCode (mapOne .leftCode (mapOne .rightCode board))
  have region := ordered geo
  have hit : Proof Δ (mem (down dst.board) (pair x r)) := (mapTwo Lists.member eq (.refl _)).eqTrans edge
  have second : Proof Δ (Pages.dotAt k dst.board N j q (.unary .succ (size src.log)) .one) :=
    Collect.adjustDot (.refl _) (.refl _) (Target.appendSize src.log b).symmEq link.marker
  exact .conjIntro (.conjIntro (.conjLeft (Region.read region hit))
    (.conjIntro link.key (.conjIntro second (.conjIntro link.marked hit))))
    (bounds dst.log region ((mapTwo Lists.member eq (.refl _)).eqTrans up))

def allocate (dom : Proof Δ (domain k (Generate.decode v).board w))
    (live : Proof Δ (Env.live (width k (Generate.decode v).board)
      (Env.obj (Env.extended false w x))))
    (step : Proof Δ (indexedData k g v m (pt w .one)))
    (old : Proof Δ (geometryAt k v)) (nextBoard : Proof Δ (geometryAt k m)) :
    Proof Δ (allocated k (header g).budget v m w x) := by
  let N := (header g).budget
  let src := Generate.decode v
  let b := debit src.board
  let dst := Generate.decode m
  let j := pt w .one
  let q := Series.handle k N src.log b j 1
  let u := Env.extended false w x
  have budget := Proof.conjLeft dom
  have tail := Proof.conjRight dom
  have data := Proof.conjRight tail
  have hj := Proof.conjLeft data
  have inside := Region.regionOfEdge (ordered old) (.conjRight (.conjRight data)) hj
  have geo := draw step inside nextBoard
  have fields := Proof.conjRight step
  have spent := Proof.conjRight (Proof.conjRight (Proof.conjRight fields))
  have fuel := Ordinary.spend (.conjLeft spent) budget
  have next := Series.next (Δ := Δ) k N src.log b j 0
  have room : Proof Δ (inBoard k dst.board q) :=
    replaceBound (mapOne (Machine.width k) (Proof.conjLeft fields)).symmEq (.refl _)
      (replaceBound (Series.next k N src.log b j 1).symmEq (.refl _) (withinSelf _))
  have prev := replaceBound (Frame.debitWidth k src.board).symmEq (.refl _) live
  have hv := extendBound (withinPrev room) (extendBound (withinPrev
    (show Proof Δ (inBoard k (Series.body k N src.log b j 1) (width k b)) from
      replaceBound next.symmEq (.refl _) (withinSelf _))) prev)
  have e := Proof.conjLeft (Env.extendEq (Δ := Δ) false u q)
  have len := (mapOne Lists.size e).eqTrans ((sizeCons _ _).eqTrans (mapOne .succ
    ((mapOne Lists.size (Proof.conjLeft (Env.extendEq false w x))).eqTrans (sizeCons _ _))))
  have back := (mapOne .rightCode (mapOne .pred e)).eqTrans
    (Script.Scan.tailEq q (Env.obj u))
  have slot₀ := SetReply.shiftPoint (Δ := Δ) w x .one
  refine .conjIntro fuel (.conjIntro ?_ (.conjIntro (pushLive u q hv room)
    (.conjIntro slot₀ (.conjRight geo))))
  exact makeReserve (withinPrev fuel)
    (replaceBound len.symmEq (.refl _) (incBound (incBound (.conjLeft tail)))) hj
    (SetReply.firstPoint u q)
    ((SetReply.shiftPoint u q .one).eqTrans (SetReply.shiftPoint w x .zero))
    ((SetReply.shiftPoint u q (.numeral 2)).eqTrans slot₀) next
    (replaceBound (.refl _) (mapOne .succ (Env.peakMap back).symmEq) prev) (.conjLeft geo)

def complete (step : Proof Δ (indexedData k g m s .zero)) (geo : Proof Δ (geometryAt k s))
    (pin : Proof Δ (.eq (Command.pointer (Generate.decode m).board) .zero))
    (paid : Proof Δ (allocated k (header g).budget v m w x)) :
    let src := Generate.decode v
    let mid := Generate.decode m
    let N := (header g).budget
    let q := Series.handle k N src.log (debit src.board) (pt w .one) 1
    let y := Env.extended false (Env.extended false w x) q
    Proof Δ (.conj (pairEvidence k N mid (Generate.decode s))
      (.conj (Env.live (width k (debit mid.board)) (Env.obj y))
        (Collect.reserve k N (firstPage k N mid) y))) := by
  let mid := Generate.decode m
  let N := (header g).budget
  let b := debit mid.board
  have link := ChoiceBatch.register k N mid.log b .zero 0 (.conjLeft step) (.conjLeft (.conjRight step))
  have next := Series.next (Δ := Δ) k N mid.log b .zero 0
  have saved := batchControl (Δ := Δ) k N mid.log b .zero 1
  have ctl := saved.eqTrans (controlEq (.refl (debit mid.board)))
  have pair : Proof Δ (pairEvidence k N mid (Generate.decode s)) :=
    .conjIntro link (.conjIntro next (.conjIntro next
      (.conjIntro (Target.appendSize _ _) (.conjIntro ((rightField ctl).eqTrans pin)
        (.conjLeft (.conjRight geo))))))
  have live := Proof.conjLeft (Proof.conjRight (Proof.conjRight paid))
  exact .conjIntro pair (.conjIntro (replaceBound (Frame.debitWidth k mid.board).symmEq (.refl _) live)
    (LocalPair.keepReserve (src := mid) (.conjLeft paid) (.conjLeft (.conjRight paid))))

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.GraphReserve
