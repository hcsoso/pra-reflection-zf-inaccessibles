import TimeTravelZF.BoundaryTablePath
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

def pathLawProof (k : Nat) (driver : Program 3)
    (p i table pc f l log w deps ctx ann kids cs H a b x₁ t₁ r₁ u₁ l₁ A₁ B₁ c₁ C₁ D₁ T Y R v L I J E P Q y X row xs book : Term n) :
    Proof Δ (pathLaw k driver p i table pc f l log w deps ctx ann kids cs H a b x₁ t₁ r₁ u₁ l₁ A₁ B₁ c₁ C₁ D₁ T Y R v L I J E P Q y X row xs book) := by
  let g := SourceBudget.input k p
  let j := two i
  let next := extendedLog k driver g i pc f l log w deps ctx ann kids
  let Γ := (rows k driver g (two j) table next y row xs book) ::
    (edgeAt k driver g i (pt w a) (pt w b)) ::
    (Inputs.inRange (Env.obj w) b) ::
    (Inputs.inRange (Env.obj w) a) ::
    (Context.equalEnv y w) ::
    (.eq (inputAt k driver g (.unary .succ j)) (.unary returnCode (packet T R (Env.obj w)))) ::
    (.eq B₁ (.unary .succ A₁)) ::
    (Saved.anchored k (header g).budget (here k driver g i).log table log (Links.number r₁)
      (joinCode 9 (joinCode 2 a b) (neg f)) Y T R w (Env.obj w) v L I J E P Q) ::
    (Internal.lower (here k driver g i).grade (required f)) ::
    (.eq (inputAt k driver g j) (.unary returnCode (packet t₁ r₁ (Env.obj w)))) ::
    (armed k driver g i table log (neg f) x₁ t₁ r₁ w (Env.obj w) u₁ l₁ A₁ B₁ c₁ C₁ D₁) ::
    (rows k driver g i table log w ctx deps cs) ::
    (WidthScan.valid (cutCell f ctx l H) (size (Env.obj w))) ::
    (Env.live (width k (here k driver g i).board) (Env.obj w)) ::
    (SourceBudget.funds (header g).budget (here k driver g i).board (cutCell f ctx l H)) ::
    (Placement.part table pc (cutCell f ctx l H)) ::
    (.eq (inputAt k driver g (.unary .succ i)) (askPair .zero)) ::
    (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero))) ::
    (Inputs.passes (checkCode k (compile k driver)) i g) :: Δ
  repeat apply Proof.impIntro
  have ok : Proof Γ (Inputs.passes (checkCode k (compile k driver)) i g) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))
  have tick : Proof Γ (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero))) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))
  have choose : Proof Γ (.eq (inputAt k driver g (.unary .succ i)) (askPair .zero)) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))
  have site : Proof Γ (Placement.part table pc (cutCell f ctx l H)) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))
  have funds : Proof Γ (SourceBudget.funds (header g).budget (here k driver g i).board (cutCell f ctx l H)) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))
  have env : Proof Γ (Env.live (width k (here k driver g i).board) (Env.obj w)) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))
  have fit : Proof Γ (WidthScan.valid (cutCell f ctx l H) (size (Env.obj w))) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))
  have old : Proof Γ (rows k driver g i table log w ctx deps cs) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))
  have before : Proof Γ (armed k driver g i table log (neg f) x₁ t₁ r₁ w (Env.obj w) u₁ l₁ A₁ B₁ c₁ C₁ D₁) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
  have cmd : Proof Γ (.eq (inputAt k driver g j) (.unary returnCode (packet t₁ r₁ (Env.obj w)))) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
  have grade : Proof Γ (Internal.lower (here k driver g i).grade (required f)) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
  have page : Proof Γ (Saved.anchored k (header g).budget (here k driver g i).log table log (Links.number r₁)
      (joinCode 9 (joinCode 2 a b) (neg f)) Y T R w (Env.obj w) v L I J E P Q) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
  have clock : Proof Γ (.eq B₁ (.unary .succ A₁)) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
  have second : Proof Γ (.eq (inputAt k driver g (.unary .succ j)) (.unary returnCode (packet T R (Env.obj w)))) := (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
  have envEq : Proof Γ (Context.equalEnv y w) := (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
  have left : Proof Γ (Inputs.inRange (Env.obj w) a) := (.logical (.premise (.succ (.succ (.succ .zero)))))
  have right : Proof Γ (Inputs.inRange (Env.obj w) b) := (.logical (.premise (.succ (.succ .zero))))
  have edge : Proof Γ (edgeAt k driver g i (pt w a) (pt w b)) := (.logical (.premise (.succ .zero)))
  have tail : Proof Γ (rows k driver g (two j) table next y row xs book) := (.logical (.premise .zero))
  have now := Proof.conjLeft (Control.recover ok)
  have ready := ChoiceBatch.prepare now tick choose (.refl _) funds
  have step := Proof.conjLeft (Proof.conjLeft (Proof.conjRight ready))
  have fuel := Ordinary.live (Proof.conjLeft funds)
  have plan := roofPlan (k := k) (Δ := Γ) (debit (here k driver g i).board)
    (i := .zero) (fitOfGap (zeroAdd _))
  have drawn₀ := Command.draw now tick (Frame.paid fuel) plan
  have start := issue ann kids ok tick choose site funds env fit old
  have raised := replaceBound (cutGrade tick choose fuel).symmEq (.refl _) grade
  have kept := pairEdge step (drawEdge drawn₀ edge)
  have law := anchoredLawProof (Δ := Γ) k driver p i table pc f l log w deps ctx ann kids cs H a b x₁ t₁ r₁ u₁ l₁ A₁ B₁ c₁ C₁ D₁ T Y R v L I J E P Q y X row xs book
  have law := Proof.impElim law start
  have law := Proof.impElim law before
  have law := Proof.impElim law cmd
  have law := Proof.impElim law raised
  have law := Proof.impElim law page
  have law := Proof.impElim law clock
  have law := Proof.impElim law drawn₀
  have law := Proof.impElim law step
  have law := Proof.impElim law second
  have law := Proof.impElim law (.conjLeft (WidthScan.cutParts fit))
  have law := Proof.impElim law envEq
  have law := Proof.impElim law left
  have law := Proof.impElim law right
  have law := Proof.impElim law kept
  have law := Proof.impElim law tail
  exact law

def pathInPRA (k : Nat) (driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (pathLaw k driver
      (.var 40) (.var 39) (.var 38) (.var 37) (.var 36) (.var 35) (.var 34) (.var 33) (.var 32) (.var 31) (.var 30) (.var 29) (.var 28) (.var 27) (.var 26) (.var 25) (.var 24) (.var 23) (.var 22) (.var 21) (.var 20)
      (.var 19) (.var 18) (.var 17) (.var 16) (.var 15) (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))))))))))))))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact pathLawProof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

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
