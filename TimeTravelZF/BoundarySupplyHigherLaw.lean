import TimeTravelZF.BoundarySupplyHigherRun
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

/-- The instance consumes its positive pair. The continuation's witness
address is not required to be the currently executing instruction. -/
def instanceLaw (k α υ α₀ υ₀ : Nat) (Γ : Aux.Ctx) (reader rest : Program 3)
    (g i q log L w xs cs u l A B c C D : Term n) :=
  let driver := program reader rest
  let tick := clockAt i
  let b := (here k driver g tick).board
  let t := Env.get cs .zero
  let recvr := TreeScan.rhs t
  Formula.imp (Inputs.passes (checkCode k (compile k driver)) tick g)
    (.imp (current k (compile k driver) g tick)
    (.imp (identityAt k driver g tick)
    (.imp (leafRows k α υ driver Γ g tick q log w xs cs)
    (.imp (registration k driver g tick (Physical.note recvr) u l A B c C D)
    (.imp (nonzeroTerm (Frame.fuel b))
    (.imp (Frame.inside k b (pt w (.numeral α)) (pt w (.numeral υ)))
    (.imp (.eq (readMode k driver reader g i) (pair .zero (pt w (.numeral υ))))
    (.imp (.eq (readMode k driver reader g (.unary .succ i)) (pair .one t))
    (.imp (Internal.lower (here k driver g (.unary .succ tick)).grade (Denials.rank (Physical.source recvr)))
    (.imp (.eq (Physical.source recvr) (formulaAt α₀ υ₀))
      (result k α υ α₀ υ₀ driver g tick q log L w (Env.get xs .zero) t u l A B c C D)))))))))))

def instanceLawProof (k α υ α₀ υ₀ : Nat) (Γ : Aux.Ctx) (reader rest : Program 3)
    (g i q log L w xs cs u l A B c C D : Term n) :
    Proof Δ (instanceLaw k α υ α₀ υ₀ Γ reader rest g i q log L w xs cs u l A B c C D) := by
  unfold instanceLaw
  dsimp only
  repeat apply Proof.impIntro
  exact runPair (reader := reader) (rest := rest) (i := i) L (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
    (readLeaf (Γ := Γ) (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

def instanceInPRA (k α υ α₀ υ₀ : Nat) (Γ : Aux.Ctx) (reader rest : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (instanceLaw k α υ α₀ υ₀ Γ reader rest
      (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7)
      (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact instanceLawProof k α υ α₀ υ₀ Γ reader rest _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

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
