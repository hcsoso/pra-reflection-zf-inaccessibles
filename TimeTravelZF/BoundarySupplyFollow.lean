import TimeTravelZF.BoundarySupplyForest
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


def running (k : Nat) (driver : Program 3) (g i table log book f x t r w m u l A B c C D : Term n) :=
  Formula.conj (Inputs.passes (checkCode k (compile k driver)) i g)
    (.conj (current k (compile k driver) g i)
    (.conj (checked k (header g).budget (here k driver g i).log table log book)
    (.conj (.eq B (.unary .succ A))
      (armed k driver g i table log f x t r w m u l A B c C D))))

def follow (old : Proof Δ (running k driver g i table log book F X T R W M v L I J E P Q))
    (hit : Proof Δ (Travel.slot book a (datum (Links.number R) f x t r w m u l A B c C D)))
    (cmd : Proof Δ (.eq (inputAt k driver g i) (.unary returnCode (packet T R M))))
    (le : Proof Δ (Internal.lower (here k driver g i).grade (Denials.rank F))) :
    Proof Δ (.conj (delivered k driver g i table F T W M v L I J E P Q)
      (.conj (Internal.lower (Links.number R) (.unary .succ (Links.number r)))
        (running k driver g (.unary .succ i) table log book f x t r w m u l A B c C D))) := by
  have data := Proof.conjRight (.conjRight old)
  have all := Proof.conjLeft data
  have parent := Proof.conjRight (.conjRight data)
  have child := read all hit
  have done := fire parent (.conjLeft old) (.conjLeft (.conjRight old))
    (cmd.eqTrans (decodeCall parent (.refl _))) le
  have next := recover parent (.conjLeft (.conjRight data)) (.conjRight child) done
  have pass := Proof.conjLeft (.conjLeft done)
  have advance := through pass (withinNext (withinSelf i)) all
  have trip := Proof.conjLeft (Proof.conjLeft (Proof.conjRight (Proof.conjLeft done)))
  exact .conjIntro done (.conjIntro (.conjLeft (.conjRight (.conjRight child)))
    (.conjIntro pass (.conjIntro (.conjLeft (.conjRight trip))
      (.conjIntro advance (.conjIntro (.conjLeft child) next)))))

def followLaw (k : Nat) (driver : Program 3) (g i table log book F X T R W M v L I J E P Q a f x t r w m u l A B c C D : Term n) :=
  Formula.imp (running k driver g i table log book F X T R W M v L I J E P Q)
    (.imp (Travel.slot book a (datum (Links.number R) f x t r w m u l A B c C D))
    (.imp (.eq (inputAt k driver g i) (.unary returnCode (packet T R M)))
    (.imp (Internal.lower (here k driver g i).grade (Denials.rank F))
      (.conj (delivered k driver g i table F T W M v L I J E P Q)
      (.conj (Internal.lower (Links.number R) (.unary .succ (Links.number r)))
        (running k driver g (.unary .succ i) table log book f x t r w m u l A B c C D))))))

def followLawProof (k : Nat) (driver : Program 3) (g i table log book F X T R W M v L I J E P Q a f x t r w m u l A B c C D : Term n) :
    Proof Δ (followLaw k driver g i table log book F X T R W M v L I J E P Q a f x t r w m u l A B c C D) := by
  unfold followLaw
  repeat apply Proof.impIntro
  exact follow (X := X) (a := a) (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero))) assumeEq

def followInPRA (k : Nat) (driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (followLaw k driver
      (.var 31) (.var 30) (.var 29) (.var 28) (.var 27) (.var 26) (.var 25) (.var 24) (.var 23) (.var 22) (.var 21) (.var 20) (.var 19) (.var 18) (.var 17) (.var 16)
      (.var 15) (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))))))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact followLawProof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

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
