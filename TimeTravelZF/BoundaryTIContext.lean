import TimeTravelZF.BoundaryTIOracleRun
import TimeTravelZF.SpecializeProof
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.HistoryInduction
open PRLogic PRA.Specialize
variable {n m : Nat} {L : Language} {Δ Γ : List (Formula n)} {A B : Formula n}

namespace Proof

def embed {n : Nat} {Δ : List (Formula n)} {A : Formula n} (d : Proof L Δ A) {Γ : List (Formula n)} (inc : PRA.Embedding Δ Γ) : Proof L Γ A :=
  match d with
  | .arithmetic h => .arithmetic (PRA.embed h inc)
  | .ti F => .ti F
  | .impIntro h => .impIntro (embed h (.keep _ inc))
  | .mp a b => .mp (embed a inc) (embed b inc)
  | .allIntro h => .allIntro (embed h (inc.map Formula.weaken))

def under (B : Formula n) (d : Proof L Δ A) : Proof L (B :: Δ) A :=
  d.embed (.skip B (.ident _))

def cut (h : Proof L Δ A) (body : Proof L (A :: Δ) B) : Proof L Δ B :=
  .mp (.impIntro body) h

def pair (l : Proof L Δ A) (r : Proof L Δ B) : Proof L Δ (.conj A B) :=
  .mp (.mp (.arithmetic (.impIntro (.impIntro (.conjIntro
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))) l) r

def left (h : Proof L Δ (.conj A B)) : Proof L Δ A :=
  .mp (.arithmetic (.impIntro (.conjLeft (.logical (.premise .zero))))) h

def right (h : Proof L Δ (.conj A B)) : Proof L Δ B :=
  .mp (.arithmetic (.impIntro (.conjRight (.logical (.premise .zero))))) h

def allElim {C : Formula (n+1)} (t : Term n) (h : Proof L Δ (.all C)) :
    Proof L Δ (C.instantiate t) :=
  .mp (.arithmetic (.impIntro (.allElim t (.logical (.premise .zero))))) h

def exIntro {C : Formula (n+1)} (t : Term n) (h : Proof L Δ (C.instantiate t)) :
    Proof L Δ (.ex C) :=
  .mp (.arithmetic (.impIntro (.exIntro t (.logical (.premise .zero))))) h

def exElim {C : Formula (n+1)} (h : Proof L Δ (.ex C))
    (body : Proof L (C :: Δ.map Formula.weaken) A.weaken) : Proof L Δ A := by
  let F := Formula.imp C A.weaken
  have all : Proof L Δ (.all F) := .allIntro (.impIntro body)
  have use : PRA.Proof Δ (.imp (.all F) (.imp (.ex C) A)) := by
    refine .impIntro (.impIntro (.exElim (.logical (.premise .zero)) ?_))
    have d : PRA.Proof (C :: (Formula.ex C :: Formula.all F :: Δ).map Formula.weaken) (Formula.all F).weaken :=
      .logical (.premise (.succ (.succ .zero)))
    have e := PRA.Proof.allElim (.var 0) d
    change PRA.Proof _ ((F.rename (Fin.cases 0 (fun i => i.succ.succ))).instantiate (.var 0)) at e
    rw [Formula.open_fresh] at e
    exact .impElim e (.logical (.premise .zero))
  exact .mp (.mp (.arithmetic use) all) h

end Proof

end TimeTravelZF.Arithmetic.HistoryInduction
