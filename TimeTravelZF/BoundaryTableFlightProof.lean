import TimeTravelZF.BoundaryTableFlight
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

set_option maxHeartbeats 1200000 in
def flightLawProof (k : Nat) (driver : Program 3) (p i table pc f l o h Z U log w ctx xs cs ann kids a b ann₁ kids₁ d m X : Term n) :
    Proof Δ (flightLaw k driver p i table pc f l o h Z U log w ctx xs cs ann kids a b ann₁ kids₁ d m X) := by
  let g := SourceBudget.input k p
  let atom := joinCode 2 a b
  let F := joinCode 9 atom (neg f)
  let row := TreeScan.push (neg F) ctx
  let bctx := TreeScan.push atom row
  let fork := TreeScan.push (neg (neg f)) row
  let H := cutCell f fork h Z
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
  let bdeps := TreeScan.push (Inputs.pick row values atom) values
  let tag := Control.cutPacket k driver g j pc₁ (neg f) o log₁ w bdeps bctx ann₁ kids₁
  let s := two j
  let Γ := (Inputs.inRange (Env.obj w) b) ::
    (Inputs.inRange (Env.obj w) a) ::
    (Internal.lower (here k driver g i).grade (required f)) ::
    (.eq (inputAt k driver g (.unary .succ (two s))) (.unary returnCode (packet T R (Env.obj w)))) ::
    (.eq (inputAt k driver g (two s)) (.unary returnCode tag)) ::
    (.eq (inputAt k driver g (.unary .succ s)) (askPair .zero)) ::
    (.eq (inputAt k driver g s) (askDraw (Permanent.roof .zero))) ::
    (.eq (inputAt k driver g (.unary .succ (two i))) (askPair .zero)) ::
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
  have start := enterLawProof (Δ := Γ) k driver p i table pc f l H o U log w ctx xs cs ann kids a b ann₁ kids₁
  have start := Proof.impElim start (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))
  have start := Proof.impElim start (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))
  have start := Proof.impElim start (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))
  have start := Proof.impElim start (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))
  have start := Proof.impElim start (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))
  have start := Proof.impElim start (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))
  have start := Proof.impElim start (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))
  have start := Proof.impElim start (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))
  have start := Proof.impElim start (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
  have start := Proof.impElim start (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
  have start := Proof.impElim start (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
  have start := Proof.impElim start (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
  have forward := Proof.conjLeft start
  have issued₀ := Proof.conjLeft forward
  have page := Proof.conjLeft (Proof.conjRight forward)
  have call := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight issued₀))))
  have envEq := resumeEnv call
  have part := Proof.conjRight (Proof.conjRight (Proof.conjRight forward))
  have rest := Proof.conjRight (Proof.conjRight (Proof.conjRight part))
  have grade : Proof Γ (Internal.lower (here k driver g i).grade (required f)) := (.logical (.premise (.succ (.succ .zero))))
  have budget := replaceBound (Proof.conjLeft rest).symmEq (.refl _) grade
  -- The empty tail establishes the final checked prefix without using the saved page.
  have pilot := throughLawProof (Δ := Γ) k driver p j table pc₁ f o h Z log₁ w row values trees ann₁ kids₁ a b Y T R v .zero I J N P Q d m (Context.resume T) X .zero .zero .zero
  have pilot := Proof.impElim pilot (.conjRight start)
  have pilot := Proof.impElim pilot (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
  have pilot := Proof.impElim pilot (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
  have pilot := Proof.impElim pilot (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
  have pilot := Proof.impElim pilot (.logical (.premise (.succ (.succ (.succ .zero)))))
  have pilot := Proof.impElim pilot budget
  have pilot := Proof.impElim pilot envEq
  have pilot := Proof.impElim pilot (.logical (.premise (.succ .zero)))
  have pilot := Proof.impElim pilot (.logical (.premise .zero))
  have pilot := Proof.impElim pilot (Inputs.initial _ _)
  have landed := Proof.conjLeft (Proof.conjRight pilot)
  have actual := throughLawProof (Δ := Γ) k driver p j table pc₁ f o h Z log₁ w row values trees ann₁ kids₁ a b Y T R v .zero I J N P Q d m (Context.resume T) X ctx xs cs
  have actual := Proof.impElim actual (.conjRight start)
  have actual := Proof.impElim actual (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
  have actual := Proof.impElim actual (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
  have actual := Proof.impElim actual (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
  have actual := Proof.impElim actual (.logical (.premise (.succ (.succ (.succ .zero)))))
  have actual := Proof.impElim actual budget
  have actual := Proof.impElim actual envEq
  have actual := Proof.impElim actual (.logical (.premise (.succ .zero)))
  have actual := Proof.impElim actual (.logical (.premise .zero))
  exact .conjIntro start (.impElim actual (completeTail _ _ page landed envEq))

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
