import TimeTravelZF.TripAgreementTriplePagesTriggers

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace Track.Batch
open Inputs Inputs.Archive Inputs.Archive.Links Inputs.Archive.Links.Cert
open Inputs.Archive.Links.Cert.Vault.Special
open Exit Reindex Lowering Placement Funding Annotation
open Vault.Correspondence (agreement)
variable {ctx xs ann refs ms log : Term n}
namespace Pages
variable {stack pc orig : Term n}

open Cert.Retype Library.Encode Source.Quote

theorem quantifierFree (N p s log stack w ctx xs ann refs ms : Term n) :
    QuantifierFree (state N p s log stack w ctx xs ann refs ms) := by
  repeat' first | apply QuantifierFree.conj | exact .eq _ _

def reset (eq : Proof Δ (.eq (Env.obj w) q))
    (old : Proof Δ (allRows N p s log w q ctx xs ann refs ms)) :
    Proof Δ (allRows N p s log w (Env.obj w) ctx xs ann refs ms) := by
  have base := mapTwo .pairCode (Proof.refl N) (mapTwo .pairCode (Proof.refl p)
    (mapTwo .pairCode (Proof.refl s) (mapTwo .pairCode (Proof.refl log)
      (mapTwo .pairCode (Proof.refl w) eq))))
  have A := Proof.conjLeft old
  exact .conjIntro (.conjIntro (.conjLeft A) (.conjIntro (.conjLeft (.conjRight A))
    ((mapTwo (Inputs.check (Inputs.inspect testAt)) (.refl _)
      (mapTwo .pairCode base (.refl _))).eqTrans (.conjRight (.conjRight A))))) (.conjRight old)

def atObject (a : Term n) (old : Proof Δ (state N p s log stack w ctx xs ann refs ms)) :
    Proof Δ (state N p s log stack (Env.extended false w a)
      (imageOf Commute.targetLift ctx) xs ann refs ms) :=
  .conjIntro (.conjLeft old) (reset (.conjLeft (Env.extendEq false w a))
    (Batch.liftAll a (.conjRight old)))

def atNumber {Γ : Ctx} (a : Term n) (same : Builds Δ (Library.Encode.env Γ) ctx)
    (old : Proof Δ (state N p s log stack w ctx xs ann refs ms)) :
    Proof Δ (state N p s log stack (Env.extended true w a)
      (val (Library.Encode.env (Γ.map F.liftN))) xs ann refs ms) :=
  .conjIntro (.conjLeft old) (reset (.conjLeft (Env.extendEq true w a))
    (Numerical.liftAll a same (.conjRight old)))

def enter (old : Proof Δ (state N p s log stack w ctx xs ann refs ms))
    (head : Proof Δ (Batch.condition N p s log w (Env.obj w) (hd d)
      x t r m (sourceF r) (Annotation.frame t) (tl d))) :
    Proof Δ (state N p s log stack w (push d ctx) (push x xs) (push t ann)
      (push r refs) (push (packet t r m) ms)) :=
  .conjIntro (.conjLeft old) (Batch.add (.conjRight old) head)
end Pages
end Track.Batch

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
