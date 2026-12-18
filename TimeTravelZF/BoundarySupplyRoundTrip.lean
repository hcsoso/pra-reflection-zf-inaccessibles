import TimeTravelZF.BoundarySupplyArmed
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


def allowanceEq (eq : Proof Δ (.eq a b)) :
    Proof Δ (.eq (Ordinary.need (Funding.depth a)) (Ordinary.need (Funding.depth b))) := by
  have h := SourceBudget.depthEq eq
  have two := mapTwo .add h h
  exact mapOne .succ (mapOne .succ (mapOne .succ (mapOne .succ (mapOne .succ (mapTwo .add two two)))))

def address (eq : Proof Δ (.eq (counter t) pc)) (sub : Proof Δ (.eq (Annotation.left t) h))
    (done : Proof Δ (delivered k driver g i table f t w m u l A B c C D)) :
    let next := Term.unary .succ i
    let dst := here k driver g next
    Proof Δ (.conj (Inputs.passes (checkCode k (compile k driver)) next g)
      (.conj (current k (compile k driver) g next)
      (.conj (Placement.part table (.unary .succ pc) h)
      (.conj (SourceBudget.funds (header g).budget dst.board h)
        (Rows.done (snapshot k dst.log dst.board) (Env.obj w) (Env.obj w) (translated k u m)))))) := by
  have head := Proof.conjLeft done
  have tail := Proof.conjRight head
  have trip := Proof.conjLeft (.conjLeft tail)
  have located := Proof.conjLeft (.conjRight tail)
  have paid := Proof.conjRight (.conjRight tail)
  have fixed := Placement.move (mapOne .succ eq.symmEq)
    (Placement.place (Placement.expand located (mapOne tableCode sub)))
  have ctl := Proof.conjLeft paid
  exact .conjIntro (.conjLeft head) (.conjIntro (.conjLeft (.conjRight trip))
    (.conjIntro fixed (.conjIntro (.conjIntro (.conjIntro (.conjLeft ctl)
      (replaceBound (.refl _) (allowanceEq sub) (.conjRight ctl)))
      (replaceBound (.refl _) (SourceBudget.demandEq sub) (.conjRight paid))) (.conjRight done))))

def restored (k : Nat) (driver : Program 3) (g i table pc l w : Term n) :=
  let j := Term.unary .succ (.unary .succ i)
  let next := Term.unary .succ j
  let dst := here k driver g next
  let u := ChoiceBatch.savedAt k driver g (.unary .succ i) .zero
  Formula.conj (Inputs.passes (checkCode k (compile k driver)) next g)
    (.conj (current k (compile k driver) g next)
    (.conj (Placement.part table (.unary .succ pc) l)
    (.conj (SourceBudget.funds (header g).budget dst.board l)
      (Rows.done (snapshot k dst.log dst.board) (Env.obj w) (Env.obj w) (translated k u (Env.obj w))))))

def closeCall (old : Proof Δ (newCall k driver g i table pc F l log w deps ctx ann kids))
    (checked : Proof Δ (Inputs.passes (checkCode k (compile k driver)) (.unary .succ (.unary .succ i)) g))
    (now : Proof Δ (current k (compile k driver) g (.unary .succ (.unary .succ i))))
    (cmd : Proof Δ (.eq (inputAt k driver g (.unary .succ (.unary .succ i)))
      (request (newNote k driver g i pc l w deps) F)))
    (le : Proof Δ (Internal.lower (here k driver g (.unary .succ (.unary .succ i))).grade
      (Denials.rank F))) :
    Proof Δ (restored k driver g i table pc l w) := by
  have done := fire old checked now cmd le
  have eq := Proof.refl (Δ := Δ) (newNote k driver g i pc l w deps)
  have pos := Annotation.tail (Annotation.tail (Annotation.tail (Annotation.tail
    (Annotation.tail (Annotation.tail (Annotation.tail eq))))))
  exact address (Annotation.head pos) (Annotation.head (Annotation.tail pos)) done

def roundTrip (k : Nat) (driver : Program 3) (g i table pc F ctx l R log w deps ann kids : Term n) :=
  let j := Term.unary .succ (.unary .succ i)
  let note := newNote k driver g i pc l w deps
  let b := (here k driver g i).board
  Formula.imp (Inputs.passes (checkCode k (compile k driver)) i g)
    (.imp (current k (compile k driver) g i)
    (.imp (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero)))
    (.imp (.eq (inputAt k driver g (.unary .succ i)) (askPair .zero))
    (.imp (Placement.part table pc (cutCell F ctx l R))
    (.imp (SourceBudget.funds (header g).budget b (cutCell F ctx l R))
    (.imp (Env.live (width k b) (Env.obj w))
    (.imp (.eq (inputAt k driver g j) (request note F))
    (.imp (Internal.lower (here k driver g j).grade (Denials.rank F))
      (.conj (newCall k driver g i table pc F l log w deps ctx ann kids)
        (restored k driver g i table pc l w))))))))))

def roundTripProof (k : Nat) (driver : Program 3) (g i table pc F ctx l R log w deps ann kids : Term n) :
    Proof Δ (roundTrip k driver g i table pc F ctx l R log w deps ann kids) := by
  unfold roundTrip
  dsimp only
  repeat apply Proof.impIntro
  let step := Term.unary .succ i
  let j := Term.unary .succ step
  let cut := cutCell F ctx l R
  let b := (here k driver g i).board
  let base := Internal.lower (here k driver g j).grade (Denials.rank F) ::
    .eq (inputAt k driver g j) (request (newNote k driver g i pc l w deps) F) ::
    Env.live (width k b) (Env.obj w) :: SourceBudget.funds (header g).budget b cut ::
    Placement.part table pc cut :: .eq (inputAt k driver g step) (askPair .zero) ::
    .eq (inputAt k driver g i) (askDraw (Permanent.roof .zero)) ::
    current k (compile k driver) g i :: Inputs.passes (checkCode k (compile k driver)) i g :: Δ
  have now : Proof base (current k (compile k driver) g i) :=
    .logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
  have tick : Proof base (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero))) :=
    .logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
  have choose : Proof base (.eq (inputAt k driver g step) (askPair .zero)) :=
    .logical (.premise (.succ (.succ (.succ (.succ (.succ .zero))))))
  have paid : Proof base (SourceBudget.funds (header g).budget b cut) :=
    .logical (.premise (.succ (.succ (.succ .zero))))
  have site : Proof base (Placement.part table pc cut) :=
    .logical (.premise (.succ (.succ (.succ (.succ .zero)))))
  have env : Proof base (Env.live (width k b) (Env.obj w)) :=
    .logical (.premise (.succ (.succ .zero)))
  have call := arm log deps ctx ann kids now tick choose site paid env
  have done := ChoiceBatch.prepare now tick choose (.refl _) paid
  have reg := Proof.conjLeft (.conjRight done)
  have pass := ChoiceBatch.extend
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))) done
  exact .conjIntro call (closeCall call pass (.conjLeft (.conjRight (.conjLeft reg)))
    (.logical (.premise (.succ .zero))) assumeEq)

def roundTripInPRA (k : Nat) (driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (roundTrip k driver
      (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6)
      (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact roundTripProof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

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
