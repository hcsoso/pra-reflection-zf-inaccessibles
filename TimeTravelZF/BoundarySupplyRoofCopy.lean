import TimeTravelZF.BoundarySupplyRoofBoard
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

open Ledger.Facts (pt)

def receiverAt (k α υ : Nat) (driver : Program 3) (g i q log w x c : Term n) :=
  Context.usable (header g).budget q (image k driver g i) log w
    (tagTerm 8 (formulaAt α υ)) x c

def copied (k α υ : Nat) (driver : Program 3) (g i q log L w c : Term n) :=
  let y := width k (here k driver g i).board
  Formula.conj (identityAt k driver g (.unary .succ i))
    (.conj (response k α υ driver g i q log w)
      (Delivery.returned (header g).budget q (image k driver g i) log L c
        (answerAt y) (certificate α υ w y)))

def copyTo (L : Term n)
    (old : Proof Δ (identityAt k driver g i))
    (out : Proof Δ (effect k driver g i z j))
    (answer : Proof Δ (response k α υ driver g i q log w))
    (caller : Proof Δ (receiverAt k α υ driver g i q log w x c)) :
    Proof Δ (copied k α υ driver g i q log L w c) := by
  have self := freshSelf out
  have step := Proof.conjLeft out
  exact .conjIntro (preserveIdentity step old) (.conjIntro answer
    (Delivery.copyReply (boardAfter step old) caller (.conjLeft answer)
      (witnessed α υ L w self (freshFlag out)) (inspected α υ w self) (geometry _ _ _ _ _ _)))

def copyLaw (k α υ : Nat) (driver : Program 3) (g i q log L w x c : Term n) :=
  Formula.imp (identityAt k driver g i)
    (.imp (effect k driver g i (pt w (.numeral α)) (pt w (.numeral υ)))
    (.imp (receiverAt k α υ driver g i q log w x c)
      (copied k α υ driver g i q log L w c)))

def copyLawProof (k α υ : Nat) (driver : Program 3) (g i q log L w x c : Term n) :
    Proof Δ (copyLaw k α υ driver g i q log L w x c) := by
  unfold copyLaw
  repeat apply Proof.impIntro
  exact copyTo L (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero)))
    (respond α υ q log w (.logical (.premise (.succ .zero)))) (.logical (.premise .zero))

def copyInPRA (k α υ : Nat) (driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (copyLaw k α υ driver
      (.var 7) (.var 6) (.var 5) (.var 4)
      (.var 3) (.var 2) (.var 1) (.var 0)))))))))) := by
  repeat apply Proof.allIntro
  exact copyLawProof k α υ driver _ _ _ _ _ _ _ _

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
