import TimeTravelZF.BoundaryTableThrough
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

def throughLawProof (k : Nat) (driver : Program 3) (p i table pc f l o F log w row xs cs ann kids a b Y T R v L I J E P Q d m y X frame A C : Term n) :
    Proof Δ (throughLaw k driver p i table pc f l o F log w row xs cs ann kids a b Y T R v L I J E P Q d m y X frame A C) := by
  let g := SourceBudget.input k p
  let atom := joinCode 2 a b
  let ctx := TreeScan.push atom row
  let deps := TreeScan.push (Inputs.pick row xs atom) xs
  let fork := TreeScan.push (neg (neg f)) row
  let H := cutCell f fork o F
  let next := extendedLog k driver g i pc (neg f) l log w deps ctx ann kids
  let tag := Control.cutPacket k driver g i pc (neg f) l log w deps ctx ann kids
  let val₁ := proofValue k driver g i pc l w deps
  let values := TreeScan.push val₁ xs
  let trees := TreeScan.push (ByTable.leaf (neg f) val₁ w tag) cs
  let j := two i
  let pc₁ := Term.binary skipLeft pc l
  let finalLog := extendedLog k driver g j pc₁ f o next w values fork d m
  let mid := here k driver g (.unary .succ i)
  let N := (header g).budget
  let base := debit mid.board
  let t₁ := newNote k driver g i pc l w deps
  let r₁ := reference log (neg f) ctx ann kids
  let u₁ := Series.body k N mid.log base .zero 1
  let A₁ := time k N mid.log base .zero 0
  let B₁ := time k N mid.log base .zero 1
  let C₁ := indices (Series.handle k N mid.log base .zero 0)
  let D₁ := indices (Series.handle k N mid.log base .zero 1)
  let Γ := (rows k driver g (two (two j)) table finalLog y frame A C) ::
    (Inputs.inRange (Env.obj w) b) ::
    (Inputs.inRange (Env.obj w) a) ::
    (Context.equalEnv y w) ::
    (Internal.lower (here k driver g i).grade (required f)) ::
    (.eq (inputAt k driver g (.unary .succ (two j))) (.unary returnCode (packet T R (Env.obj w)))) ::
    (.eq (inputAt k driver g (two j)) (.unary returnCode tag)) ::
    (.eq (inputAt k driver g (.unary .succ j)) (askPair .zero)) ::
    (.eq (inputAt k driver g j) (askDraw (Permanent.roof .zero))) ::
    (branchResult k driver p i table pc f l H log w row xs cs ann kids a b Y T R v L I J E P Q) :: Δ
  repeat apply Proof.impIntro
  have start : Proof Γ (branchResult k driver p i table pc f l H log w row xs cs ann kids a b Y T R v L I J E P Q) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
  have tick : Proof Γ (.eq (inputAt k driver g j) (askDraw (Permanent.roof .zero))) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
  have choose : Proof Γ (.eq (inputAt k driver g (.unary .succ j)) (askPair .zero)) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
  have cmd : Proof Γ (.eq (inputAt k driver g (two j)) (.unary returnCode tag)) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
  have second : Proof Γ (.eq (inputAt k driver g (.unary .succ (two j))) (.unary returnCode (packet T R (Env.obj w)))) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
  have grade : Proof Γ (Internal.lower (here k driver g i).grade (required f)) := (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
  have envEq : Proof Γ (Context.equalEnv y w) := (.logical (.premise (.succ (.succ (.succ .zero)))))
  have left : Proof Γ (Inputs.inRange (Env.obj w) a) := (.logical (.premise (.succ (.succ .zero))))
  have right : Proof Γ (Inputs.inRange (Env.obj w) b) := (.logical (.premise (.succ .zero)))
  have tail : Proof Γ (rows k driver g (two (two j)) table finalLog y frame A C) := (.logical (.premise .zero))
  have issued₀ := Proof.conjLeft start
  have ok := Proof.conjLeft issued₀
  have call := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight issued₀))))
  have stored := Proof.conjRight (Proof.conjRight start)
  have saved := Proof.conjLeft stored
  have kept := Proof.conjRight stored
  have site := Proof.conjLeft kept
  have funds := Proof.conjLeft (Proof.conjRight kept)
  have rest := Proof.conjRight (Proof.conjRight kept)
  have fit := Proof.conjLeft rest
  have env := Proof.conjLeft (Proof.conjRight rest)
  have last := Proof.conjRight (Proof.conjRight rest)
  have budget := replaceBound (Proof.conjLeft last).symmEq (.refl _) grade
  have edge := Proof.conjLeft (Proof.conjRight last)
  have old := Proof.conjRight (Proof.conjRight last)
  have clock := Saved.nextTime (Δ := Γ) k N mid.log base .zero 0
  have law := pathLawProof (Δ := Γ) k driver p j table pc₁ f o next w values fork d m trees F a b
    val₁ t₁ r₁ u₁ .zero A₁ B₁ N C₁ D₁ T Y R v L I J E P Q y X frame A C
  have law := Proof.impElim law ok
  have law := Proof.impElim law tick
  have law := Proof.impElim law choose
  have law := Proof.impElim law site
  have law := Proof.impElim law funds
  have law := Proof.impElim law env
  have law := Proof.impElim law fit
  have law := Proof.impElim law old
  have law := Proof.impElim law call
  have law := Proof.impElim law cmd
  have law := Proof.impElim law budget
  have law := Proof.impElim law saved
  have law := Proof.impElim law clock
  have law := Proof.impElim law second
  have law := Proof.impElim law envEq
  have law := Proof.impElim law left
  have law := Proof.impElim law right
  have law := Proof.impElim law edge
  have law := Proof.impElim law tail
  exact law

def throughInPRA (k : Nat) (driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (throughLaw k driver
      (.var 33) (.var 32) (.var 31) (.var 30) (.var 29) (.var 28) (.var 27) (.var 26) (.var 25) (.var 24) (.var 23) (.var 22) (.var 21) (.var 20) (.var 19) (.var 18) (.var 17)
      (.var 16) (.var 15) (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))))))))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact throughLawProof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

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
