import TimeTravelZF.BoundaryTablePagePairs
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Merge
variable {z w q : Term n}

open Sequence.Journey (addr)
variable {l o f h : Term n}

namespace Reserve
variable {A B C D E F L H J : Term n}

namespace History
variable {R S : Term n}

namespace Generate
variable {policy : Program 3}

namespace Command
variable {cfg : Header n} {src : Row n} {e : Term n}

namespace Launch
variable {driver : Program 3}

namespace BankSeed
variable {X W I U V : Term n}

namespace Numerals
variable {M : Term n}

namespace Batch
variable {P Q : Term n}

namespace Supply
open Travel.Agreement Travel.Agreement.ProofTree.Depth
open TreeScan.Library (Site Reach)
open TreeScan.Library.Encode (code val)
open Source.Quote (num)
variable {pc xs : Term n} {idx depth nums : Nat} {term : Aux.Num} {Γ : Aux.Ctx}
variable {PC EnvCode Values fallback : Program 3}

namespace Physical
open ChoiceBatch (Link linked)
variable {log ctx cs key mark pivot tick₁ tick₂ credit hist₁ hist₂ : Term n}

open Travel.Agreement.ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (noteAt refAt)
variable {receiver : Term n}


namespace Opening
namespace Birth
open Cert.Vault.Special
open Prefix.Check (entries)
variable {ar past : Term n}

namespace OrdinaryCall
variable {table frame deps ann kids : Term n}

open Annotation (keyDot markDot keyData markData counter)
open Travel.Funding (required depth demand)

namespace TableCopy

namespace Pages
variable {src₀ : Row n}

open Travel (size)
namespace Collect
variable {dst₀ : Row n}

def firstPage (k : Nat) (N : Term n) (row : Row n) :=
  Series.body k N row.log (debit row.board) .zero 1

def prepared (k : Nat) (N a v h : Term n) (row : Row n) :=
  Formula.conj (trio k row.board N a v h)
    (.conj (.eq (width k row.board) (Ordinary.bump 3 v))
      (.eq (size row.log) (Ordinary.bump 3 h)))

def draw (step : Proof Δ (matchesRow dst₀ (History.Insertion.issue k cfg src₀ x))) :
    let b := debit src₀.board
    Proof Δ (prepared k cfg.budget (level k b x) (width k b) (size src₀.log) dst₀) := by
  let b := debit src₀.board
  let a := level k b x
  let p := src₀.log
  let N := cfg.budget
  have eq := Proof.conjLeft (Proof.conjRight step)
  have len := (History.Insertion.lengthEq (Δ := Δ) k N p b x a).eqTrans
    (mapOne .succ ((History.Insertion.lastEq k N p b x a).eqTrans
      (mapOne .succ (History.Insertion.middleEq k N p b x))))
  have log := (Target.appendSize (Δ := Δ) (History.Insertion.secondLog k N p b x)
    (History.Insertion.firstRoof k N p b x a)).eqTrans
    (mapOne .succ ((Target.appendSize (History.Insertion.firstLog p b)
      (History.Insertion.base k N p b x)).eqTrans (mapOne .succ (Target.appendSize p b))))
  exact .conjIntro (changeBoard eq (allThree _ _ _ _ _)) (.conjIntro
    ((mapOne (Machine.width k) eq).eqTrans len) ((mapOne Lists.size (Proof.conjLeft step)).eqTrans log))

def stored (step : Proof Δ (Batch.Mixed.pairResult k policy g i))
    (old : Proof Δ (prepared k (header g).budget a v h (Batch.Mixed.now k policy g i))) :
    let N := (header g).budget
    let src := Batch.Mixed.now k policy g i
    let dst := Batch.Mixed.now k policy g (.unary .succ i)
    let past := firstPage k N src
    Proof Δ (Support.stored N (fst (snapshot k dst.log dst.board)) (page k N dst)
      (Ordinary.bump 2 v) (Ordinary.bump 2 h) .one (Prefix.Check.body k past)) := by
  let N := (header g).budget
  let src := Batch.Mixed.now k policy g i
  let dst := Batch.Mixed.now k policy g (.unary .succ i)
  let p := src.log
  let b := debit src.board
  let past := firstPage k N src
  have data := Proof.conjRight (Proof.conjRight step)
  have eq := Proof.conjLeft (Proof.conjRight data)
  have pos := (Frame.debitWidth k src.board).eqTrans (Proof.conjLeft (Proof.conjRight old))
  have clock := Proof.conjRight (Proof.conjRight old)
  have pos₁ := (Series.next (Δ := Δ) k N p b .zero 0).eqTrans (mapOne .succ pos)
  have time₁ := (Target.appendSize p b).eqTrans (mapOne .succ clock)
  have slot := (mapTwo Lists.lookup (Proof.conjLeft data) time₁.symmEq).eqTrans
    (Series.archived (l := 1) (h := 2) k N p b .zero (by decide))
  have len : Proof Δ (.eq (Travel.width (Prefix.Check.body k past)) (Ordinary.bump 4 v)) :=
    (Birth.pageSize (Δ := Δ) (k := k) (u := past) (past := Prefix.Check.body k past)
      (pairFields.left _ _)).eqTrans pos₁
  have last := Proof.conjRight (Proof.conjRight (Proof.conjLeft old))
  have a₀ := inSeries N p 1 last
  have a₁ := normalize pos clock (Series.ordinaryAt (l := 0) (h := 1) k N p b .zero (by decide))
  have b₀ := inSeries N dst.log 1 (onBoard eq (inSeries N p 2 last))
  have b₁ := inSeries N dst.log 1 (onBoard eq (normalize pos clock
    (Series.ordinaryAt (l := 0) (h := 2) k N p b .zero (by decide))))
  have b₂ := inSeries N dst.log 1 (onBoard eq (normalize pos₁ time₁
    (Series.ordinaryAt (l := 1) (h := 2) k N p b .zero (by decide))))
  exact .conjIntro (pageSlot k _ slot) (.conjIntro len (.conjIntro (projected a₀)
    (.conjIntro (projected a₁) (.conjIntro (projected b₀)
      (.conjIntro (projected b₁) (projected b₂))))))

open History.Insertion (base middle firstLog secondLog)

def above (N p : Term n) (hx : Proof Δ (inBoard k b x)) :
    let a := level k b x
    Proof Δ (mem (down (History.Insertion.board k N p b x a)) (pair x (.unary .succ (width k b)))) := by
  let a := level k b x
  let u := History.Insertion.base k N p b x
  let v := History.Insertion.middle k N p b x
  have size₁ := History.Insertion.middleEq (Δ := Δ) k N p b x
  have size₂ := History.Insertion.lastEq (Δ := Δ) k N p b x a
  have old : Proof Δ (inBoard k u x) := replaceBound size₁.symmEq (.refl _) (withinNext hx)
  have keep : Proof Δ (.eq (level k u x) a) :=
    Frame.levelOfPrefix hx (fun hit => Frame.birthSlot N p .zero a .zero _ hit)
  have edge := roofAbove N (firstLog p b) .one old (replaceBound (.refl _) keep.symmEq (withinSelf a))
  have final := Permanent.preserve N (secondLog k N p b x) .one a .one
    (.binary (Machine.upperEdges k) (History.Insertion.firstRoof k N p b x a) a)
    (replaceBound size₂.symmEq (.refl _) (withinNext old))
    (replaceBound size₂.symmEq (.refl _) (withinSelf (.unary .succ v))) edge
  exact (mapTwo Lists.member (.refl _) (mapTwo .pairCode (.refl _) size₁.symmEq)).eqTrans final

def extra (step : Proof Δ (matchesRow dst₀ (History.Insertion.issue k cfg src₀ x)))
    (hx : Proof Δ (inBoard k (debit src₀.board) x)) :
    let v := width k (debit src₀.board)
    let h := size src₀.log
    let past := firstPage k cfg.budget dst₀
    Proof Δ (Support.Check.extra cfg.budget (Ordinary.bump 2 v) (Ordinary.bump 2 h) x
      (Prefix.Check.body k past)) := by
  let N := cfg.budget
  let b := debit src₀.board
  let v := width k b
  let h := size src₀.log
  let w := debit dst₀.board
  let past := firstPage k N dst₀
  have prep := draw step
  have data := Proof.conjLeft (Proof.conjRight step)
  have wide := (Frame.debitWidth k dst₀.board).eqTrans (Proof.conjLeft (Proof.conjRight prep))
  have pos : Proof Δ (inBoard k w x) :=
    replaceBound wide.symmEq (.refl _) (withinNext (withinNext (withinNext hx)))
  have mid : Proof Δ (inBoard k w (.unary .succ v)) :=
    replaceBound wide.symmEq (.refl _) (withinNext (withinSelf (Ordinary.bump 2 v)))
  have eq : Proof Δ (.eq (parts w) (parts dst₀.board)) :=
    (mapOne .leftCode (pairFields.right _ _)).eqTrans (pairFields.left _ _)
  have edge : Proof Δ (mem (down w) (pair x (.unary .succ v))) :=
    changeMem (mapOne .rightCode eq) (changeMem (mapOne .rightCode
      (mapOne .leftCode (mapOne .rightCode data))) (above N src₀.log hx))
  have keep := Permanent.preserve N dst₀.log .zero .zero .one
    (.binary (Machine.upperEdges k) w .zero) pos mid edge
  have graph : Proof Δ (.eq (Support.pageBelow (Prefix.Check.body k past)) (down past)) :=
    mapOne .rightCode ((mapOne .leftCode (pairFields.right _ _)).eqTrans (pairFields.left _ _))
  have dot₁ := projected (inSeries N dst₀.log 1 (Proof.conjLeft (Proof.conjRight (Proof.conjLeft prep))))
  have pv := predSucc (Δ := Δ) (.unary .succ v)
  have ph := predSucc (Δ := Δ) (.unary .succ h)
  have point := mapTwo .pairCode (.refl (.one : Term n)) (mapTwo .pairCode ph
    (mapTwo .pairCode (.refl N) (mapOne Lists.indices pv)))
  exact .conjIntro (((mapTwo Lists.lookup (.refl _) pv).eqTrans dot₁).eqTrans (mapOne .succ point.symmEq))
    (.conjIntro (replaceBound pv.symmEq (.refl _) (withinNext hx))
      ((mapTwo Lists.member graph (mapTwo .pairCode (.refl _) pv)).eqTrans keep))

def room (step : Proof Δ (matchesRow dst₀ (History.Insertion.issue k cfg src₀ x)))
    (entry : Proof Δ (Ordinary.entry src₀.board h)) :
    Proof Δ (Internal.lower (Frame.fuel (firstPage k cfg.budget dst₀)) (.numeral 2)) := by
  let b := debit src₀.board
  have initial : Proof Δ (Internal.lower (Frame.fuel src₀.board) (.numeral 4)) :=
    extendBound (.conjRight entry) (Ordinary.liftBy 4
      (fitOfGap (zeroAdd (Ordinary.bump 1 (Ordinary.twice (Ordinary.twice h))))))
  have ctl := (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode
    (Proof.conjLeft (Proof.conjRight step))))).eqTrans
    ((History.Insertion.control k cfg.budget src₀.log b x (level k b x)).eqTrans (controlEq (.refl b)))
  have mid : Proof Δ (Internal.lower (Frame.fuel dst₀.board) (.numeral 3)) :=
    replaceBound (leftField ctl).symmEq (.refl _) (prevAllowance initial)
  have final := Frame.pastControls (Δ := Δ) k cfg.budget dst₀.log dst₀.board .zero .one
    (.binary (Machine.upperEdges k) (debit dst₀.board) .zero)
  exact replaceBound (leftField final).symmEq (.refl _) (prevAllowance mid)

end Collect
end Pages
end TableCopy
end OrdinaryCall
end Birth
end Opening
end Physical
end Supply
end Batch
end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
