import TimeTravelZF.BoundarySupplyHigherInstall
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

namespace Saved
open Track.Batch (Directed)
open Prefix.Check (project)
variable {Y Z : Term n}

namespace Dependencies
variable {book row : Term n}
open Travel (size)

variable {T : Term n}
open Track.Batch (packet)

namespace Scope
variable {ledger : Term n}
open Exit (neg)

namespace Coverage
variable {slots : Term n}
open Annotation (consEq)

namespace Directory
variable {dir orig ident : Term n}
open Links.History (item)

namespace Stage

namespace Mobile
variable {pool bound : Term n}

namespace RoofStep

variable {α υ : Nat} {child : Aux.Tree} {bs : List Bool} {env : Term n}
open Command (witnessSite higherBody)

open Positive.FirstCut (continueAt)
variable {cursorCode objectsCode : Program 3}

open Prefix.Check (paged)
open Ledger.Seal

open Regularity
open Ledger.Facts (pt)
variable {α₀ υ₀ : Nat}

open Paste.Route
open ObjectWalk (pairElim)

namespace Higher
open Aux.Boundary (higher localRoofs withHigher)

namespace Control
variable {init : Program 1} {step rest : Program 3}

open Travel.Birth (boundedEdge)


def pagesNonempty (ok : Proof Δ (Inputs.passes (checkCode k policy) i g)) :
    Proof Δ (Inputs.inRange (Saved.Pages.pages k policy g i) .zero) := by
  have word₀ := (zeroEq (Δ := Δ) k policy g).eqTrans (seedEq _ _ _)
  have page₀ := Proof.conjLeft (decodeEq (src := seedRow k g (prior g)) word₀)
  have hit := Series.archived (Δ := Δ) k (header g).budget (header g).archive
    (header g).base (header g).height (l := 3) (h := 4) (by decide)
  have saved := (mapTwo Lists.lookup page₀ (.refl _)).eqTrans hit
  have kept := Saved.Pages.keep (i := .zero) ok (fitOfGap (zeroAdd i)) saved
  exact extendBound (Grid.inside kept) (incBound (fitOfGap (zeroAdd _)))

def launched (k : Nat) (driver : Program 3) (g i table pc F l q log L w xs ctx ann kids cs h j r : Term n) :=
  Formula.conj (installed k driver g i table pc F l log w xs ctx ann kids)
    (cutRows k driver g i table pc F l q log L w xs ctx ann kids cs h j r)

def launchLaw (k : Nat) (driver : Program 3) (p i table pc F l R q log L w xs ctx ann kids cs h j r : Term n) :=
  let g := SourceBudget.input k p
  let row := here k driver g i
  let check := Inputs.passes (n := n) (checkCode k (compile k driver))
  Formula.imp (check i g)
    (.imp (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero)))
    (.imp (.eq (inputAt k driver g (.unary .succ i)) (askPair .zero))
    (.imp (Placement.part table pc (cutCell F ctx l R))
    (.imp (SourceBudget.funds (header g).budget row.board (cutCell F ctx l R))
    (.imp (Env.live (width k row.board) (Env.obj w))
    (.imp (.eq (size L) (size row.log))
    (.imp (aligned (header g).budget q (snapshot k row.log row.board) log L w ctx xs cs)
      (.conj (check (two i) g) (launched k driver g i table pc F l q log L w xs ctx ann kids cs h j r)))))))))

def launchCut (ann kids h j r : Term n)
    (ok : Proof Δ (Inputs.passes (checkCode k (compile k driver)) i (SourceBudget.input k p)))
    (tick : Proof Δ (.eq (inputAt k driver (SourceBudget.input k p) i) (askDraw (Permanent.roof .zero))))
    (choose : Proof Δ (.eq (inputAt k driver (SourceBudget.input k p) (.unary .succ i)) (askPair .zero)))
    (site : Proof Δ (Placement.part table pc (cutCell F ctx l R)))
    (funds : Proof Δ (SourceBudget.funds (header (SourceBudget.input k p)).budget
      (here k driver (SourceBudget.input k p) i).board (cutCell F ctx l R)))
    (env : Proof Δ (Env.live (width k (here k driver (SourceBudget.input k p) i).board) (Env.obj w)))
    (len : Proof Δ (.eq (size L) (size (here k driver (SourceBudget.input k p) i).log)))
    (rows : Proof Δ (aligned (header (SourceBudget.input k p)).budget q
      (snapshot k (here k driver (SourceBudget.input k p) i).log
        (here k driver (SourceBudget.input k p) i).board) log L w ctx xs cs)) :
    let g := SourceBudget.input k p
    Proof Δ (.conj (Inputs.passes (checkCode k (compile k driver)) (two i) g)
      (launched k driver g i table pc F l q log L w xs ctx ann kids cs h j r)) := by
  have info := recover ok
  have ready := ChoiceBatch.prepare (.conjLeft info) tick choose (.refl _) funds
  have first := (Inputs.yes (giveGuard (.conjLeft (.conjLeft ready)))).eqTrans ok
  have second := (Inputs.yes (giveGuard (.conjLeft (.conjLeft (.conjLeft (.conjRight ready)))))).eqTrans first
  have captured := captureCut ann kids h j r (.conjLeft info) tick choose site funds env
    (.conjIntro (.conjRight info) (.conjIntro (pagesNonempty ok) (.conjIntro len rows)))
  exact .conjIntro second (.conjIntro (installCall (.conjLeft captured)) captured)

def launchLawProof (k : Nat) (driver : Program 3) (p i table pc F l R q log L w xs ctx ann kids cs h j r : Term n) :
    Proof Δ (launchLaw k driver p i table pc F l R q log L w xs ctx ann kids cs h j r) := by
  unfold launchLaw
  dsimp only
  repeat apply Proof.impIntro
  exact launchCut ann kids h j r (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

def launchInPRA (k : Nat) (driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (launchLaw k driver
      (.var 18) (.var 17) (.var 16) (.var 15) (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9)
      (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact launchLawProof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end Control
end Higher
end RoofStep
end Mobile
end Stage
end Directory
end Coverage
end Scope
end Dependencies
end Saved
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
