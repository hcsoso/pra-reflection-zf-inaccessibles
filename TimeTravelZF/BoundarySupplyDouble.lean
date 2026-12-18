import TimeTravelZF.BoundarySupplyShiftProgram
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

namespace Copy

open Track.Batch (packet)
variable {T : Term n}

def compute (outer : Proof Δ (armed k driver g i table log F X T R W M v L I J E P Q))
    (inner : Proof Δ (armed k driver g i table log f x t r w m u l A B c C D)) :
    let q := ChoiceBatch.pasteData (header g).budget (markDot T) (Annotation.origin T) L I J E P Q
    Proof Δ (.eq (.binary (copyCode k) (packet T R M) (packet t r m))
      (packet (packetNote k v q t A B c C D) r (translated k v m))) := by
  have top := Proof.conjLeft outer
  have reg := Proof.conjLeft (Proof.conjRight outer)
  have active := ChoiceBatch.unpack reg
  have src := Proof.conjRight (Proof.conjRight (Proof.conjLeft top))
  have link := ChoiceBatch.unpack (Proof.conjLeft (Proof.conjRight inner))
  have old := Proof.conjRight (Proof.conjRight (Proof.conjLeft (Proof.conjLeft inner)))
  have eq : Proof Δ (.eq (noteAt (packet T R M)) T) := pairFields.left _ _
  have page := Proof.conjLeft (identify top reg)
  have info := mapOne .rightCode (mapOne .rightCode (mapOne .rightCode eq))
  have key := (mapOne .leftCode info).eqTrans (keyEq active src)
  have arg := mapOne .leftCode (mapOne .rightCode (mapOne .rightCode info))
  have off := offsetEq (k := k) (t := noteAt (packet T R M)) (arg.eqTrans page)
  have credit := leftField (rightField (rightField key))
  refine (copyEq _ _ _).eqTrans ((unpackEq _ _ _ _ _ _).eqTrans
    (recodeEq _ _ _ _ _ off ?_ (keyEq link old) (markEq link old)))
  exact mapOne .pred (credit.eqTrans (paidFields _ _ _ _ (Reserve.amount _ _ _ _)).symmEq)

def doubleResult (k : Nat) (driver : Program 3) (g i table log f t r w m u l A B c C D F T W M v L I J E P Q : Term n) :=
  let q := ChoiceBatch.pasteData (header g).budget (markDot T) (Annotation.origin T) L I J E P Q
  let next := Term.unary .succ i
  let note := packetNote k v q t A B c C D
  let images := translated k v m
  Formula.conj (delivered k driver g i table F T W M v L I J E P Q)
    (.conj (armed k driver g next table log f (payload k v t) note r w images u l A B
      (remaining c q) (translated k v C) (translated k v D))
      (delivered k driver g next table f note w images u l A B (remaining c q)
        (translated k v C) (translated k v D)))

def runTwo (outer : Proof Δ (armed k driver g i table log F X T R W M v L I J E P Q))
    (inner : Proof Δ (armed k driver g i table log f x t r w m u l A B c C D))
    (checked : Proof Δ (Inputs.passes (checkCode k (compile k driver)) i g))
    (now : Proof Δ (current k (compile k driver) g i))
    (le : Proof Δ (Internal.lower (here k driver g i).grade (Denials.rank F)))
    (sub : Proof Δ (Internal.lower (Denials.rank F) (required f)))
    (first : Proof Δ (.eq (inputAt k driver g i) (.unary returnCode (packet T R M))))
    (second : Proof Δ (.eq (inputAt k driver g (.unary .succ i))
      (.unary returnCode (.binary (copyCode k) (packet T R M) (packet t r m))))) :
    Proof Δ (doubleResult k driver g i table log f t r w m u l A B c C D F T W M v L I J E P Q) := by
  have done := fire outer checked now (first.eqTrans (decodeCall outer (.refl _))) le
  have cont := nest inner done sub
  have cmd := second.eqTrans (mapOne returnCode (compute outer inner))
  exact .conjIntro done (.conjIntro (.conjLeft cont) (.impElim (.conjRight cont) cmd))

def doubleCall (k : Nat) (driver : Program 3) (g i table log f x t r w m u l A B c C D F X T R W M v L I J E P Q : Term n) :=
  Formula.imp (armed k driver g i table log F X T R W M v L I J E P Q)
    (.imp (armed k driver g i table log f x t r w m u l A B c C D)
    (.imp (Inputs.passes (checkCode k (compile k driver)) i g)
    (.imp (current k (compile k driver) g i)
    (.imp (Internal.lower (here k driver g i).grade (Denials.rank F))
    (.imp (Internal.lower (Denials.rank F) (required f))
    (.imp (.eq (inputAt k driver g i) (.unary returnCode (packet T R M)))
    (.imp (.eq (inputAt k driver g (.unary .succ i))
      (.unary returnCode (.binary (copyCode k) (packet T R M) (packet t r m))))
      (doubleResult k driver g i table log f t r w m u l A B c C D F T W M v L I J E P Q))))))))

def doubleCallProof (k : Nat) (driver : Program 3) (g i table log f x t r w m u l A B c C D F X T R W M v L I J E P Q : Term n) :
    Proof Δ (doubleCall k driver g i table log f x t r w m u l A B c C D F X T R W M v L I J E P Q) := by
  unfold doubleCall
  repeat apply Proof.impIntro
  exact runTwo (X := X) (R := R) (x := x)
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) assumeEq

def doubleCallInPRA (k : Nat) (driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (doubleCall k driver
      (.var 29) (.var 28) (.var 27) (.var 26) (.var 25) (.var 24) (.var 23) (.var 22) (.var 21) (.var 20) (.var 19) (.var 18) (.var 17) (.var 16) (.var 15)
      (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact doubleCallProof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end Copy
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
