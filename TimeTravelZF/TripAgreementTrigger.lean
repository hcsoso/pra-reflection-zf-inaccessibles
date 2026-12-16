import TimeTravelZF.TripAgreementNote

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace Rows
open Inputs.Archive.Links.Cert.Vault.Special

def frameLive (N x h c : Term n) (tag m len : Nat) (lt : m < len+len)
    (live : Proof Δ (Env.live (count s) (Env.obj w))) :
    Proof Δ (Env.live (count (output N s x (.numeral len)))
      (Env.obj (frameAt w (count s) h c tag m))) := by
  have widthEq := (advanceWidth (Δ := Δ) N s x len).symmEq
  refine Env.saveLive _ (Env.enlarge live (fitOfGap widthEq)) ?_
  have sum := numeralSum (Δ := Δ) (m+1) (len+len-(m+1))
  rw [show m+1+(len+len-(m+1)) = len+len by omega] at sum
  exact fitOfGap ((mapTwo .add (addSucc _ _).symmEq (.refl _)).eqTrans
    ((addAssoc _ _ _).eqTrans ((mapTwo .add (.refl _) sum).eqTrans widthEq)))

def initialized (s t fr : Term n) := onNote s t (Env.obj fr) (Env.obj fr) (Env.obj fr)

def insertion (N x y h c : Term n) (live : Proof Δ (Env.live (count s) (Env.obj w))) :
    let u := output N s x (.numeral 2)
    let v := post N u y .zero
    let leftF := frameAt w (count s) h c 3 1
    let rightF := frameAt w (count s) h c 4 1
    Proof Δ (.conj (initialized (post N v y .zero) (Mixed.note N u y leftF) leftF)
      (initialized (post N v y .zero) (Mixed.note N v y rightF) rightF)) := by
  let u := output N s x (.numeral 2)
  exact .conjIntro
    (drawNote N y (.numeral 2) (saveNote N y _ (frameLive N x h c 3 1 2 (by decide) live)))
    (saveNote N y _ (Env.enlarge (frameLive N x h c 4 1 2 (by decide) live)
      (fitOfGap (advanceWidth N u y 2).symmEq)))

def collection (N x h c : Term n) (live : Proof Δ (Env.live (count s) (Env.obj w))) :
    let u := output N s x (.numeral 4)
    let fr := frameAt w (count s) h c 5 5
    Proof Δ (initialized (post N u x .zero) (Mixed.note N u x fr) fr) :=
  saveNote N x _ (frameLive N x h c 5 5 4 (by decide) live)
end Rows

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
