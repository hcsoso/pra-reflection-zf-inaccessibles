import TimeTravelZF.BoundaryTableEnter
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

namespace Direct
open ByTable (checks)

def enterLawProof (k : Nat) (driver : Program 3) (p i table pc f l H o U log w ctx xs cs ann kids a b ann₁ kids₁ : Term n) :
    Proof Δ (enterLaw k driver p i table pc f l H o U log w ctx xs cs ann kids a b ann₁ kids₁) := by
  let g := SourceBudget.input k p
  let atom := joinCode 2 a b
  let F := joinCode 9 atom (neg f)
  let row := TreeScan.push (neg F) ctx
  let bctx := TreeScan.push atom row
  let keep := unaryCell 1 (TreeScan.push (neg (neg f)) row) (TreeScan.push (neg (neg f)) bctx) H
  let branch := cutCell (neg f) bctx o keep
  let right := cutCell atom row branch U
  let cell := cutCell F ctx l right
  let j := two i
  let pc₁ := Term.unary .succ (.binary skipLeft pc l)
  let log₁ := extendedLog k driver g i pc F l log w xs ctx ann kids
  let Y := proofValue k driver g i pc l w xs
  let T := newNote k driver g i pc l w xs
  let R := reference log F ctx ann kids
  let trees := TreeScan.push (ByTable.leaf F Y w (packet T R (Env.obj w))) cs
  let values := TreeScan.push Y xs
  let mid := here k driver g (.unary .succ i)
  let N := (header g).budget
  let base := debit mid.board
  let v := Series.body k N mid.log base .zero 1
  let I := time k N mid.log base .zero 0
  let J := time k N mid.log base .zero 1
  let P := indices (Series.handle k N mid.log base .zero 0)
  let Q := indices (Series.handle k N mid.log base .zero 1)
  let Γ := (.eq (inputAt k driver g (.unary .succ (two i))) (askPair .zero)) ::
    (.eq (inputAt k driver g (two i)) (askDraw (Permanent.roof .zero))) ::
    (Ledger.Physical.aligned (snapshot k (here k driver g i).log (here k driver g i).board) ctx xs cs) ::
    (mem ctx atom) ::
    (rows k driver g i table log w ctx xs cs) ::
    (WidthScan.valid cell (size (Env.obj w))) ::
    (Env.live (width k (here k driver g i).board) (Env.obj w)) ::
    (SourceBudget.funds (header g).budget (here k driver g i).board cell) ::
    (Placement.part table pc cell) ::
    (.eq (inputAt k driver g (.unary .succ i)) (askPair .zero)) ::
    (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero))) ::
    (Inputs.passes (checkCode k (compile k driver)) i g) :: Δ
  repeat apply Proof.impIntro
  have start := bypassLawProof (Δ := Γ) k driver p i table pc f l branch U log w ctx xs cs ann kids a b
  have start := Proof.impElim start (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))
  have start := Proof.impElim start (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
  have start := Proof.impElim start (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
  have start := Proof.impElim start (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
  have start := Proof.impElim start (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
  have start := Proof.impElim start (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
  have start := Proof.impElim start (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
  have start := Proof.impElim start (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
  have start := Proof.impElim start (.logical (.premise (.succ (.succ (.succ .zero)))))
  have start := Proof.impElim start (.logical (.premise (.succ (.succ .zero))))
  have issued₀ := Proof.conjLeft start
  have ok := Proof.conjLeft issued₀
  have input := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight issued₀)))
  have middle := Proof.conjRight (Proof.conjRight start)
  have site := Proof.conjLeft middle
  have paid := Proof.conjLeft (Proof.conjRight middle)
  have rest := Proof.conjRight (Proof.conjRight middle)
  have fit := Proof.conjLeft rest
  have env := Proof.conjLeft (Proof.conjRight rest)
  have atRow := Proof.conjRight (Proof.conjRight (Proof.conjRight rest))
  have law := branchLawProof (Δ := Γ) k driver p j table pc₁ f o H log₁ w row values trees ann₁ kids₁ a b
    Y T R v .zero I J N P Q
  have law := Proof.impElim law ok
  have law := Proof.impElim law (.logical (.premise (.succ .zero)))
  have law := Proof.impElim law (.logical (.premise .zero))
  have law := Proof.impElim law site
  have law := Proof.impElim law paid
  have law := Proof.impElim law env
  have law := Proof.impElim law fit
  have law := Proof.impElim law (.conjRight input)
  have law := Proof.impElim law (.conjLeft atRow)
  have law := Proof.impElim law (.conjRight atRow)
  have law := Proof.impElim law (.conjLeft input)
  exact .conjIntro start law

def enterInPRA (k : Nat) (driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (enterLaw k driver
      (.var 19) (.var 18) (.var 17) (.var 16) (.var 15) (.var 14) (.var 13) (.var 12) (.var 11) (.var 10)
      (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact enterLawProof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end Direct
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
