import TimeTravelZF.BoundarySupplyBlock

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

namespace Paste
open Travel.Birth (boundedEdge)
open Ledger.Seal
open Prefix.Check (paged rowValue trace)
variable {ar : Term n}


def viewEq (k : Nat) (pages : Proof Δ (.eq P p)) (eq : Proof Δ (.eq B b)) :
    Proof Δ (.eq (snapshot k P B) (snapshot k p b)) := by
  have ds := mapTwo (Lists.transform (Prefix.Check.reader k))
    (mapOne Lists.indices (mapOne (Machine.width k) eq)) eq
  have ar := mapTwo (Lists.transform (pageReader k)) pages (.refl .zero)
  have graph := mapOne .leftCode (mapOne .rightCode eq)
  exact mapTwo .pairCode ar (mapTwo .pairCode ds (mapTwo .pairCode graph (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode eq)))))

def move (eq : Proof Δ (.eq t s)) (old : Proof Δ (tracked k L s d j v)) :
    Proof Δ (tracked k L t d j v) := by
  have rest := Proof.conjRight old
  have facts := Proof.conjRight (Proof.conjRight rest)
  have tests := mapTwo .pairCode eq (.refl d)
  have dots := mapOne .leftCode (mapOne .rightCode eq.symmEq)
  have rel := Color.Picture.identical v dots
  exact .conjIntro (.conjLeft old)
    (.conjIntro ((mapTwo (Inputs.check Ledger.Block.test) (.refl _)
      (mapTwo .pairCode (.refl _) tests)).eqTrans (.conjLeft rest))
    (.conjIntro ((mapTwo (Inputs.check Steps.test) (.refl _) tests).eqTrans
      (.conjLeft (.conjRight rest)))
    (.conjIntro (Ledger.moveTag rel (.conjLeft facts)) (Travel.Birth.moveEdge eq (.conjRight facts)))))

def issuedAt (cfg : Header n) (j : Term n)
    (ok : Proof Δ (pre k src L w a z W r h t c f U)) :
    let dst := write k cfg src (Bank.base z) j
    Proof Δ (tracked k (Prefix.tags L j) (snapshot k dst.log dst.board)
      (width k (debit src.board)) j (Ledger.Facts.pt w a)) := by
  let M := cfg.budget
  let b := debit src.board
  let ar := archive k (pagesAt k M src.log b (Bank.base z) j)
  have hx := chargedLive (Proof.conjRight (Proof.conjLeft ok))
  have al := Proof.conjLeft (Proof.conjRight ok)
  have data := Proof.conjRight (Proof.conjRight (Proof.conjRight ok))
  have post := Prefix.fromStart M j hx (Proof.conjRight data)
  have lower := Proof.impElim (.impElim (uniformBelow k M src.log b (Bank.base z) W r j) hx)
    (Proof.conjLeft data)
  have live := Numerals.active (success M src.log j hx)
  have upper := Proof.conjLeft (Proof.conjRight post)
  have edge := Prefix.composeAt hx live (Proof.conjLeft post) upper
    (Proof.conjRight (Proof.conjRight lower)) (Proof.conjLeft (Proof.conjRight (Proof.conjRight post)))
  exact .conjIntro (fitOfGap (Permanent.widthEq _ _).symmEq)
    (.conjIntro (Prefix.Check.block ar M j hx al)
    (.conjIntro (Prefix.Check.steps ar M j hx al)
    (.conjIntro (Prefix.Check.linkTag ar post) (Prefix.Check.edge ar live upper edge))))

def data (N receiver l A B c C D : Term n) :=
  ChoiceBatch.pasteData N (secondDot receiver) (original receiver) l A B c C D

def landed (k : Nat) (policy : Program 3) (g i receiver u l A B c C D : Term n) :=
  let mid := now k policy g (.unary .succ i)
  let dst := now k policy g (.unary .succ (.unary .succ i))
  let ticket := data (header g).budget receiver l A B c C D
  Formula.conj (.eq dst.log mid.log) (.eq dst.board (Merge.output k u mid.board ticket))

def landing (ok : Proof Δ (receipt k policy g i receiver u l A B c C D))
    (cmd : Proof Δ (.eq (action k policy g (.unary .succ i))
      (word k (now k policy g (.unary .succ i)) receiver H))) :
    Proof Δ (landed k policy g i receiver u l A B c C D) := by
  have funds := Proof.conjLeft (Proof.conjRight ok)
  have guard := (ChoiceBatch.unpack (Proof.conjLeft ok)).guards
    (positiveOf (extendBound funds (Denials.positive _)))
  have out := travelEq (H := H) (.refl _) (.refl _) guard
  have eq := (succEq k policy g (.unary .succ i)).eqTrans
    ((normalEq (.refl _) cmd k (fst g)).eqTrans (updateEq _ _ _ _))
  have op := (mapOne .pred (leftField out)).eqTrans (predSucc .one)
  have written := Generate.third eq (liveEq op.symmEq (.succNotZero .zero))
  have fields := rightField (rightField out)
  have yz := rightField (leftField (leftField fields))
  have idx := rightField (rightField (leftField fields))
  have key := leftField (leftField (rightField fields))
  have marker := rightField (leftField (rightField fields))
  have page := leftField (rightField (rightField fields))
  have pivot := leftField (rightField (rightField (rightField fields)))
  have args := mapTwo .pairCode key (mapTwo .pairCode marker
    (mapTwo .pairCode pivot (mapTwo .pairCode idx yz)))
  have row := leftField (leftField written)
  exact .conjIntro (leftField row)
    ((rightField row).eqTrans (mapThree (Machine.Trip.pasteCode k) page (.refl _) args))

end Paste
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
