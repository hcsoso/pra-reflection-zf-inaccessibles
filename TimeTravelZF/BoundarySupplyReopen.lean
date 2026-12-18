import TimeTravelZF.BoundarySupplyWait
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

variable {T : Term n}

/-- Only the two relevant log positions matter, even if intervening
entries have themselves added further references. -/
def rebind (old : Proof Δ (anchored k N p table log j f x t r w m u l A B c C D))
    (parent : Proof Δ (Travel.slot s j (Env.get log j)))
    (child : Proof Δ (Travel.slot s (Links.number r) (Links.target t r))) :
    Proof Δ (anchored k N p table s j f x t r w m u l A B c C D) := by
  have eq := indexCongr (Inputs.value parent)
  have lt := replaceBound (.refl _) (mapOne .succ eq.symmEq) (Proof.conjRight (.conjLeft old))
  have fixed := changeBoard (.refl p) (mapTwo getDefault (.refl p) eq) (Proof.conjRight (.conjRight old))
  have value := Proof.conjLeft fixed
  have tail := Proof.conjRight value
  have tag := Proof.conjRight (Proof.conjRight (Proof.conjLeft tail))
  exact .conjIntro (.conjIntro (Grid.inside parent) lt) (.conjIntro (.conjLeft (.conjRight old))
    (.conjIntro (.conjIntro (.conjLeft value) (.conjIntro
      (.conjIntro (Grid.inside child) (.conjIntro child tag)) (.conjRight tail))) (.conjRight fixed)))

def reopen (old : Proof Δ (anchored k (header g).budget (here k driver g i).log table log
      (Links.number R) f x t r w m u l A B c C D))
    (outer : Proof Δ (armed k driver g j table s F X T R W M v L I J E P Q))
    (clock : Proof Δ (.eq J (.unary .succ I)))
    (ok : Proof Δ (Inputs.passes (checkCode k (compile k driver)) j g))
    (le : Proof Δ (Internal.lower j i))
    (parent : Proof Δ (Travel.slot s (Links.number R) (Env.get log (Links.number R))))
    (child : Proof Δ (Travel.slot s (Links.number r) (Links.target t r)))
    (done : Proof Δ (delivered k driver g j table F T W M v L I J E P Q)) :
    Proof Δ (armed k driver g (.unary .succ j) table s f x t r w m u l A B c C D) :=
  recover outer clock (rebind (wait ok le old) parent child) done

def replay (k : Nat) (driver : Program 3) (g i j table log s f x t r w m u l A B c C D F X T R W M v L I J E P Q : Term n) :=
  Formula.imp (anchored k (header g).budget (here k driver g i).log table log
      (Links.number R) f x t r w m u l A B c C D)
    (.imp (armed k driver g j table s F X T R W M v L I J E P Q)
    (.imp (.eq J (.unary .succ I))
    (.imp (Inputs.passes (checkCode k (compile k driver)) j g)
    (.imp (Internal.lower j i)
    (.imp (Travel.slot s (Links.number R) (Env.get log (Links.number R)))
    (.imp (Travel.slot s (Links.number r) (Links.target t r))
    (.imp (delivered k driver g j table F T W M v L I J E P Q)
      (armed k driver g (.unary .succ j) table s f x t r w m u l A B c C D))))))))

def replayProof (k : Nat) (driver : Program 3) (g i j table log s f x t r w m u l A B c C D F X T R W M v L I J E P Q : Term n) :
    Proof Δ (replay k driver g i j table log s f x t r w m u l A B c C D F X T R W M v L I J E P Q) := by
  unfold replay
  repeat apply Proof.impIntro
  exact reopen (i := i) (log := log) (F := F) (X := X) (T := T) (R := R) (W := W) (M := M)
    (v := v) (L := L) (I := I) (J := J) (E := E) (P := P) (Q := Q)
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))

def replayInPRA (k : Nat) (driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (replay k driver
      (.var 31) (.var 30) (.var 29) (.var 28) (.var 27) (.var 26) (.var 25) (.var 24) (.var 23) (.var 22) (.var 21) (.var 20) (.var 19) (.var 18) (.var 17) (.var 16)
      (.var 15) (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))))))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact replayProof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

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
