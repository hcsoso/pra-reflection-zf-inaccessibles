import TimeTravelZF.BoundarySupplyRoofCopy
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

def rowsAt (k : Nat) (driver : Program 3) (g i q log w ctx xs cs : Term n) :=
  let row := here k driver g i
  Context.checks (header g).budget q (snapshot k row.log row.board) log w ctx xs cs

def carryRows (step : Proof Δ (drawn k driver g i y j a e))
    (old : Proof Δ (rowsAt k driver g i q log w ctx xs cs)) :
    Proof Δ (rowsAt k driver g (.unary .succ i) q log w ctx xs cs) := by
  have next := Proof.conjRight (.conjRight (.conjRight step))
  exact Preserve.transport (.conjLeft next) (.conjRight next)
    (Preserve.birth _ _ _ _ _ (Preserve.pay old))

def callerAt (rows : Proof Δ (rowsAt k driver g (.unary .succ i) q log w ctx xs cs))
    (site : Proof Δ (Travel.slot ctx r (tagTerm 8 (formulaAt α υ))))
    (saved : Proof Δ (Travel.slot cs r c)) :
    Proof Δ (receiverAt k α υ driver g i q log w (Env.get xs r) c) :=
  Context.take (Inputs.change (Inputs.value site) (.refl _) (Inputs.value saved)
    (Inputs.atRow rows (Grid.inside site)))

def receipt (k α υ : Nat) (driver : Program 3) (g i q log L w ctx xs cs c : Term n) :=
  Formula.conj (rowsAt k driver g (.unary .succ i) q log w ctx xs cs)
    (copied k α υ driver g i q log L w c)

def receive (L : Term n)
    (old : Proof Δ (identityAt k driver g i))
    (rows : Proof Δ (rowsAt k driver g i q log w ctx xs cs))
    (site : Proof Δ (Travel.slot ctx r (tagTerm 8 (formulaAt α υ))))
    (saved : Proof Δ (Travel.slot cs r c))
    (out : Proof Δ (effect k driver g i z j))
    (answer : Proof Δ (response k α υ driver g i q log w)) :
    Proof Δ (receipt k α υ driver g i q log L w ctx xs cs c) := by
  have updated := carryRows (.conjLeft out) rows
  exact .conjIntro updated (copyTo L old out answer (callerAt updated site saved))

def receiveLaw (k α υ : Nat) (driver : Program 3) (g i q log L w ctx xs cs r c : Term n) :=
  Formula.imp (identityAt k driver g i)
    (.imp (rowsAt k driver g i q log w ctx xs cs)
    (.imp (Travel.slot ctx r (tagTerm 8 (formulaAt α υ)))
    (.imp (Travel.slot cs r c)
    (.imp (effect k driver g i (pt w (.numeral α)) (pt w (.numeral υ)))
      (receipt k α υ driver g i q log L w ctx xs cs c)))))

def receiveLawProof (k α υ : Nat) (driver : Program 3) (g i q log L w ctx xs cs r c : Term n) :
    Proof Δ (receiveLaw k α υ driver g i q log L w ctx xs cs r c) := by
  unfold receiveLaw
  repeat apply Proof.impIntro
  exact receive L (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))
    (respond α υ q log w (.logical (.premise .zero)))

def receiveInPRA (k α υ : Nat) (driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (receiveLaw k α υ driver
      (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5)
      (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))) := by
  repeat apply Proof.allIntro
  exact receiveLawProof k α υ driver _ _ _ _ _ _ _ _ _ _ _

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
