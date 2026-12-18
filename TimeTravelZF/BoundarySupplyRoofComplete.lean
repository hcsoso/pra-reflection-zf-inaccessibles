import TimeTravelZF.BoundarySupplyRoofReads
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

def edgesOfTrip (out : Proof Δ (effect k driver g i (pt w (.numeral α)) (pt w (.numeral υ))))
    (site : Proof Δ (Travel.slot ctx r (tagTerm 8 (formulaAt α υ))))
    (saved : Proof Δ (Travel.slot cs r receiver))
    (reg : Proof Δ (registration k driver g i (Physical.note receiver) u l A B c C D))
    (shape : Proof Δ (.eq (Physical.source receiver) (formulaAt α₀ υ₀)))
    (done : Proof Δ (roundTrip k α υ α₀ υ₀ driver g i q log L w ctx xs cs receiver u l A B c C D)) :
    Proof Δ (inFrame k α₀ υ₀ driver g i receiver u) := by
  have mid := Proof.conjLeft done
  have link := carryLink (.conjLeft out) reg
  have caller := callerAt (.conjLeft mid) site saved
  have alignment := readBoth link caller shape
  exact restoreEdges out (.conjLeft (.conjRight mid)) link (.conjLeft (.conjRight done)) alignment

def verify (L : Term n)
    (old : Proof Δ (Inputs.passes (checkCode k (compile k driver)) i g))
    (id₀ : Proof Δ (identityAt k driver g i))
    (rows : Proof Δ (rowsAt k driver g i q log w ctx xs cs))
    (site : Proof Δ (Travel.slot ctx r (tagTerm 8 (formulaAt α υ))))
    (saved : Proof Δ (Travel.slot cs r receiver))
    (reg : Proof Δ (registration k driver g i (Physical.note receiver) u l A B c C D))
    (cmd : Proof Δ (.eq (inputAt k driver g (.unary .succ i))
      (OrdinaryCall.request (Physical.note receiver) (Physical.source receiver))))
    (le : Proof Δ (Internal.lower (here k driver g (.unary .succ i)).grade
      (Denials.rank (Physical.source receiver))))
    (shape : Proof Δ (.eq (Physical.source receiver) (formulaAt α₀ υ₀)))
    (out : Proof Δ (effect k driver g i (pt w (.numeral α)) (pt w (.numeral υ)))) :
    Proof Δ (.conj (inFrame k α₀ υ₀ driver g i receiver u)
      (roundTrip k α υ α₀ υ₀ driver g i q log L w ctx xs cs receiver u l A B c C D)) := by
  have done := completeTrip L old id₀ rows site saved reg cmd le shape out (respond α υ q log w out)
  exact .conjIntro (edgesOfTrip out site saved reg shape done) done

def verifiedLaw (k α υ α₀ υ₀ : Nat) (driver : Program 3)
    (g i q log L w ctx xs cs r receiver u l A B c C D : Term n) :=
  Formula.imp (Inputs.passes (checkCode k (compile k driver)) i g)
    (.imp (identityAt k driver g i)
    (.imp (rowsAt k driver g i q log w ctx xs cs)
    (.imp (Travel.slot ctx r (tagTerm 8 (formulaAt α υ)))
    (.imp (Travel.slot cs r receiver)
    (.imp (registration k driver g i (Physical.note receiver) u l A B c C D)
    (.imp (.eq (inputAt k driver g (.unary .succ i))
      (OrdinaryCall.request (Physical.note receiver) (Physical.source receiver)))
    (.imp (Internal.lower (here k driver g (.unary .succ i)).grade
      (Denials.rank (Physical.source receiver)))
    (.imp (.eq (Physical.source receiver) (formulaAt α₀ υ₀))
    (.imp (effect k driver g i (pt w (.numeral α)) (pt w (.numeral υ)))
      (.conj (inFrame k α₀ υ₀ driver g i receiver u)
        (roundTrip k α υ α₀ υ₀ driver g i q log L w ctx xs cs receiver u l A B c C D)))))))))))

def verifiedLawProof (k α υ α₀ υ₀ : Nat) (driver : Program 3)
    (g i q log L w ctx xs cs r receiver u l A B c C D : Term n) :
    Proof Δ (verifiedLaw k α υ α₀ υ₀ driver g i q log L w ctx xs cs r receiver u l A B c C D) := by
  unfold verifiedLaw
  repeat apply Proof.impIntro
  exact verify L (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

def verifiedInPRA (k α υ α₀ υ₀ : Nat) (driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (verifiedLaw k α υ α₀ υ₀ driver
      (.var 17) (.var 16) (.var 15) (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9)
      (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact verifiedLawProof k α υ α₀ υ₀ driver _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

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
