import TimeTravelZF.CertificateControllerData

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template
open Program PRLogic PRA Scan Assembly Walk
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (Slots extend plug)
variable {n m j : Nat} {Δ : List (Formula n)} {w g : Term n} {σ : Slots n m}

namespace Standard

def Admissible.up (v : Admissible Δ σ w) : Admissible Δ (extend σ) (.unary .succ w) :=
  ⟨Pattern.extendOk v.valid,v.stable.push⟩

def Admissible.plug (v : Admissible Δ σ w) (f : Fin j → Term m) :
    Admissible Δ (Pattern.plug σ f) w where
  valid := Pattern.plugOk v.valid f
  stable := by
    constructor
    · intro d c le i
      exact copyExpr .shift _ _ _ (v.stable.shift d c le) (f i)
    · intro d c le i t
      exact copyExpr (.inst t) _ _ _ (fun l => v.stable.subst d c le l t) (f i)

theorem pattern (σ : Slots n m) (A : Formula m) : form σ A = Pattern.form σ A := by
  induction A with
  | falsum | eq => rfl
  | imp _ _ l r =>
    have e := congr (congrArg arrow (l σ)) (r σ)
    exact e
  | conj _ _ l r =>
    have e := congr (congrArg Assembly.conj (l σ)) (r σ)
    exact e
  | all _ h => exact congrArg bind (h (extend σ))
  | ex _ h => exact congrArg Maximal.existsCode (h (extend σ))

def applyFixed (v : Admissible Δ σ w) (G : Ambient Δ w) {A : Formula m}
    (h : Proof [] A) : Row Δ w (G.tail 0) (Pattern.form σ A) := by
  rw [← pattern]
  exact reuse v G h

end Standard

namespace Root
variable {Δ₂ : List (Formula 2)}
def table (r : Action 2) {d x y : Term 2} (p : Proof Δ₂ (.eq (r.term d x) y)) :
    Proof Δ₂ (.eq (r.term d (Layout.tableTerm x)) (Layout.tableTerm y)) :=
  unary r _ (unary r _ p)

def arguments (k : Nat) (w x : Term 2) :
    Standard.Admissible Δ₂ (Layout.arguments k (RootCode.root w x)) w where
  valid := Layout.argumentsOk k (RootCode.rootOk w x)
  stable := by
    constructor
    · intro d j h i
      have p := rootShift (Δ := Δ₂) w x d j h
      exact Fin.cases p (Fin.cases (unary .shift (Layout.symbol k) p)
        (Fin.cases (table .shift p) (fun j => Fin.elim0 j))) i
    · intro d j h i t
      have p := rootSubst (Δ := Δ₂) w x d j h t
      exact Fin.cases p (Fin.cases (unary (.inst t) (Layout.symbol k) p)
        (Fin.cases (table (.inst t) p) (fun j => Fin.elim0 j))) i

def fields (k : Nat) (w x : Term 2) :
    Standard.Admissible Δ₂ (Layout.slotsFor k (RootCode.root w x)) (FamilyCode.inner w) :=
  (arguments k w x).up.up.plug (Layout.pattern k)

end Root
end TimeTravelZF.Arithmetic.Certificate.Template
