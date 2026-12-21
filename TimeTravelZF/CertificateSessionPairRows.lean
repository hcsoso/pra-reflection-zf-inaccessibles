import TimeTravelZF.CertificateSessionSetPrices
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

variable {src₀ dst₀ : Row n}

open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.PairStep renaming result → pairData
set_option maxHeartbeats 3000000
namespace PairRows
variable {firstRow secondRow : Term n}

def pairDiag (step : Proof Δ (pairData k g firstRow secondRow)) :
    let row := Generate.decode secondRow
    Proof Δ (Color.Checked.diagonal (snapshot k row.log row.board)) := by
  let now := Generate.decode firstRow
  let N := (header g).budget
  let b := debit now.board
  let u := Series.body k N now.log b .zero 1
  let p := Series.logAt k N now.log b .zero 1
  have eq := Proof.conjLeft (Proof.conjRight step)
  exact afterDiagonal (k := k) (N := N) (p := p) (b := u) (c := .one) (i := .zero) (f := .one)
    (e := .binary (Machine.upperEdges k) u .zero) _ eq

def launchPair (table log pc : Term n)
    (step : Proof Δ (pairData k g firstRow secondRow))
    (early : Proof Δ (Env.live (Series.handle k (header g).budget (Generate.decode firstRow).log
      (debit (Generate.decode firstRow).board) .zero 0) (Env.obj w)))
    (funds : Proof Δ (Internal.lower (header g).budget (required f))) :
    let src := Generate.decode firstRow
    let dst := Generate.decode secondRow
    Proof Δ (issuedAt k (header g).budget dst table log f src.log (debit src.board) pc w) :=
  issue (dst₀ := Generate.decode secondRow) table log pc
    (ChoiceBatch.register k (header g).budget _ _ .zero 0
      (.conjLeft step) (.conjLeft (.conjRight step))) (pairDiag step) early funds

def secondKey (step : Proof Δ (pairData k g firstRow secondRow)) :
    let N := (header g).budget
    Proof Δ (.eq (atKey k N (Generate.decode secondRow))
      (Ordinary.bump 2 (atKey k N (Generate.decode firstRow)))) := by
  let now := Generate.decode firstRow
  let N := (header g).budget
  let b := debit now.board
  have eq := Proof.conjLeft (Proof.conjRight step)
  have len := (Series.next (Δ := Δ) k N now.log b .zero 1).eqTrans
    (mapOne .succ (Series.next k N now.log b .zero 0))
  exact (Frame.debitWidth k _).eqTrans ((mapOne (Machine.width k) eq).eqTrans len)

def bothEarly (step : Proof Δ (matchesRow (Generate.decode firstRow)
      (History.Insertion.issue k (header g) src₀ x)))
    (pair₀ : Proof Δ (pairData k g firstRow secondRow))
    (early : Proof Δ (Env.live (width k src₀.board) (Env.obj w))) (c : Term n) :
    let v := width k src₀.board
    let h := Term.unary Lists.size src₀.log
    let N := (header g).budget
    Proof Δ (.conj (Env.live (atKey k N (Generate.decode firstRow))
      (Env.obj (triggerFrame 3 w v c h)))
      (Env.live (atKey k N (Generate.decode secondRow))
        (Env.obj (triggerFrame 4 w v c h)))) := by
  let v := width k src₀.board
  have eq := firstKey step
  have first := replaceBound eq.symmEq (.refl _) (withinNext (withinNext (withinNext early)))
  have wide := replaceBound eq.symmEq (.refl _) (withinNext (withinNext (withinSelf (.unary .succ v))))
  have next := secondKey pair₀
  have second := replaceBound next.symmEq (.refl _) (withinNext (withinNext first))
  have wider := replaceBound next.symmEq (.refl _) (withinNext (withinNext wide))
  exact .conjIntro (Env.saveLive _ first wide) (Env.saveLive _ second wider)

open Copy

def keepDraw (old : Proof Δ (registered k (header g).budget (Generate.decode firstRow)
      table log f x t r w m u l A B c C D))
    (step : Proof Δ (pairData k g firstRow secondRow)) :
    Proof Δ (registered k (header g).budget (Generate.decode secondRow)
      table log f x t r w m u l A B c C D) := by
  have data := step
  have pages := Proof.conjLeft data
  have board := Proof.conjLeft (Proof.conjRight data)
  have next := series .zero 2 (pay (Proof.conjLeft old))
  have link := (ChoiceBatch.unpack (Proof.conjRight old)).pay.series .zero 2
  exact .conjIntro (change (Paste.viewEq k pages board) next) (link.change pages board).give

end PairRows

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
