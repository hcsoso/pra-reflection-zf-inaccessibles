import TimeTravelZF.BoundarySupplyReturnRows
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


def delivered (k : Nat) (driver : Program 3) (g i table f t w m u l A B c C D : Term n) :=
  let next := here k driver g (.unary .succ i)
  Formula.conj (resumed k driver g i table t u l A B c C D f)
    (Rows.done (snapshot k next.log next.board) (Env.obj w) (Env.obj w) (translated k u m))

def deliver (old : Proof Δ (atStep k driver g i table log f x t r w m))
    (reg : Proof Δ (registration k driver g i t u l A B c C D))
    (checked : Proof Δ (Inputs.passes (checkCode k (compile k driver)) i g))
    (now : Proof Δ (current k (compile k driver) g i))
    (cmd : Proof Δ (.eq (inputAt k driver g i) (request t f)))
    (le : Proof Δ (Internal.lower (here k driver g i).grade (Denials.rank f)))
    (pin : Proof Δ (.eq (Command.pointer u) .zero)) :
    Proof Δ (delivered k driver g i table f t w m u l A B c C D) := by
  have done := resume old reg checked now cmd le pin
  exact .conjIntro done (returnRows old reg (.conjLeft (.conjRight done)))

def returnCheck (k : Nat) (driver : Program 3) (g i table log f x t r w m u l A B c C D : Term n) :=
  Formula.imp (atStep k driver g i table log f x t r w m)
    (.imp (registration k driver g i t u l A B c C D)
    (.imp (Inputs.passes (checkCode k (compile k driver)) i g)
    (.imp (current k (compile k driver) g i)
    (.imp (.eq (inputAt k driver g i) (request t f))
    (.imp (Internal.lower (here k driver g i).grade (Denials.rank f))
    (.imp (.eq (Command.pointer u) .zero)
      (delivered k driver g i table f t w m u l A B c C D)))))))

def returnCheckProof (k : Nat) (driver : Program 3) (g i table log f x t r w m u l A B c C D : Term n) :
    Proof Δ (returnCheck k driver g i table log f x t r w m u l A B c C D) := by
  unfold returnCheck
  repeat apply Proof.impIntro
  exact deliver (log := log) (x := x) (r := r)
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) assumeEq

def returnCheckInPRA (k : Nat) (driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (returnCheck k driver
      (.var 16) (.var 15) (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8)
      (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact returnCheckProof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _


def encodedRegistration (v a d pc h w deps : Term n)
    (link : Link Δ k N p b x z u j l A B c C D) :
    let t := Annotation.encode x z j a d (Prefix.Check.body k u) v pc h w deps
    Proof Δ (ChoiceBatch.linked k N p b (keyDot t) (markDot t) u (Annotation.origin t)
      l A B c C D) := by
  let t := Annotation.encode x z j a d (Prefix.Check.body k u) v pc h w deps
  have eq := Proof.refl (Δ := Δ) t
  have keyEq := Annotation.head eq
  have markerEq := Annotation.head (Annotation.tail eq)
  have pivotEq := Annotation.head (Annotation.tail (Annotation.tail eq))
  have idx := mapOne Lists.indices pivotEq.symmEq
  have dotEq := mapTwo .pairCode (Proof.refl l) (mapTwo .pairCode (Proof.refl .one)
    (mapTwo .pairCode (Proof.refl A) (mapTwo .pairCode (Proof.refl N) idx)))
  have out : Link Δ k N p b (keyDot t) (markDot t) u (Annotation.origin t) l A B c C D :=
    ⟨(mapTwo Lists.member (.refl _) (mapTwo .pairCode keyEq markerEq)).eqTrans link.marked,
      (mapTwo (Machine.ordinary k) (.refl _) keyEq).eqTrans link.key,
      (mapTwo (Machine.ordinary k) (.refl _) markerEq).eqTrans link.marker,link.past,
      (mapTwo (Machine.ordinary k) (.refl _) pivotEq).eqTrans (link.pivot.eqTrans (mapOne .succ dotEq)),
      (mapTwo Lists.lookup (.refl _) pivotEq).eqTrans (link.seen.eqTrans (mapOne .succ keyEq.symmEq)),
      replaceBound (.refl _) (mapOne .succ keyEq.symmEq) link.bound,
      (mapTwo Lists.member (.refl _) (mapTwo .pairCode keyEq keyEq)).eqTrans link.selfLink⟩
  exact out.give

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
