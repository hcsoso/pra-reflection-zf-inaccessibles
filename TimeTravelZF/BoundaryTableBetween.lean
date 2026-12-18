import TimeTravelZF.BoundaryTableEndpoint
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

def witnessPoint (k : Nat) (driver : Program 3) (g i u : Term n) :=
  Merge.image k u (width k (here k driver g i).board)

def bracket (k : Nat) (driver : Program 3) (g i u w a b : Term n) :=
  let dst := here k driver g (two i)
  let s := snapshot k dst.log dst.board
  let y := witnessPoint k driver g i u
  Formula.conj (between k dst.board (pt w a) y (pt w b))
    (.conj (agrees s y y) (.conj (Travel.Birth.boundedEdge s (pt w a) y)
      (Travel.Birth.boundedEdge s y (pt w b))))

def imageSelf (eq : Proof Δ (.eq s (Paste.state k ar u b (Travel.fields a d v j z))))
    (old : Proof Δ (agrees (paged past k b) x x)) :
    Proof Δ (agrees s (Merge.image k u x) (Merge.image k u x)) :=
  OrdinaryCall.changeAgreement eq (carryAgreement ar u a d v j z old)

def bracketOf (out : Proof Δ (effect k driver g i (pt w a) (pt w b)))
    (id₀ : Proof Δ (identityAt k driver g (.unary .succ i)))
    (old : Proof Δ (armed k driver g i table log f x t r w m u l A B c C D))
    (done : Proof Δ (delivered k driver g (.unary .succ i) table f t w m u l A B c C D))
    (rel : Proof Δ (Rows.done (snapshot k (here k driver g i).log (here k driver g i).board)
      (Env.obj w) m (Env.obj w)))
    (left : Proof Δ (Inputs.inRange (Env.obj w) a))
    (right : Proof Δ (Inputs.inRange (Env.obj w) b)) :
    Proof Δ (bracket k driver g i u w a b) := by
  let src := (here k driver g i).board
  let mid := here k driver g (.unary .succ i)
  have step := Proof.conjLeft out
  have call := RoofStep.keep old step
  have low := readCoordinate id₀ call (replaceBound (Proof.conjLeft rel).symmEq (.refl _) left)
    (drawAgreement step (Rows.decode (Inputs.atRow rel left)))
  have high := readCoordinate id₀ call (replaceBound (Proof.conjLeft rel).symmEq (.refl _) right)
    (drawAgreement step (Rows.decode (Inputs.atRow rel right)))
  have result := Proof.conjLeft (Proof.conjLeft (Proof.conjRight (Proof.conjLeft done)))
  have land := Proof.conjRight (.conjRight (.conjRight (.conjRight (.conjRight result))))
  have len := Proof.conjLeft (.conjRight (.conjRight out))
  have bound : Proof Δ (inBoard k mid.board (width k src)) :=
    replaceBound len.symmEq (.refl _) (withinSelf _)
  have eq := Proof.conjRight (.conjRight (.conjRight (.conjRight step)))
  have hit := (mapTwo (Machine.ordinary k) eq (Frame.debitWidth k src).symmEq).eqTrans
    (born _ _ _ _ _ _ _ _)
  let dst := here k driver g (two i)
  let ar := archive k dst.log
  have landing := Regularity.landed land
  have edges := transferBoth landing low high bound hit
    (.conjLeft (.conjRight (.conjRight (.conjRight out))))
  have self := imageSelf (Paste.viewEq k (.refl dst.log) land) (freshSelf out)
  have fresh := landing.right bound
  exact .conjIntro edges (.conjIntro self (.conjIntro
    (Prefix.Check.edge ar (landing.left low.reads.saved) fresh (.conjLeft (.conjRight edges)))
    (Prefix.Check.edge ar fresh (landing.left high.reads.saved) (.conjRight (.conjRight edges)))))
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
