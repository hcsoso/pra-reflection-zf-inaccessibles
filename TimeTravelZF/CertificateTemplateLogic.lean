import TimeTravelZF.CertificateTemplateScope

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n m : Nat} {Δ : List (Formula n)} {Γ : List (Formula m)}
variable {A B : Formula m} {w g a b t p q : Term n}
variable {C : Encoding n} {S : Scope C Δ} {e : C.E m}

def intro (v : S.Valid e w) (G : Ambient Δ w) (h : Output C e G (A :: Γ) B) :
    Output C e G Γ (.imp A B) :=
  ⟨_,introArithmetic (S.env v (G.valid 0) Γ) (S.syntaxOk v A) (S.syntaxOk v B) h.check⟩

def mp (v : S.Valid e w) (G : Ambient Δ w)
    (h : Output C e G Γ (.imp A B)) (r : Output C e G Γ A) : Output C e G Γ B :=
  ⟨_,applyRow (S.env v (G.valid 0) Γ) (S.syntaxOk v B) h.check r.check⟩

def fst (v : S.Valid e w) (G : Ambient Δ w) (h : Output C e G Γ (.conj A B)) :
    Output C e G Γ A :=
  ⟨_,leftRow (S.env v (G.valid 0) Γ) (S.syntaxOk v A) h.check⟩

def snd (v : S.Valid e w) (G : Ambient Δ w) (h : Output C e G Γ (.conj A B)) :
    Output C e G Γ B :=
  ⟨_,rightRow (S.env v (G.valid 0) Γ) (S.syntaxOk v B) h.check⟩

def logical (L : Binders S) {m : Nat} {e : C.E m} {w : Term n}
    (v : S.Valid e w) (G : Ambient Δ w) {Γ : List (Formula m)} {A : Formula m}
    (h : Derivation Γ A) : Output C e G Γ A := by
  match h with
  | .premise i => exact assumptionRow (S.env v (G.valid 0) _) (S.syntaxOk v _) i
  | .impIntro h => exact intro v G (logical L v G h)
  | .impElim h r => exact mp v G (logical L v G h) (logical L v G r)
  | .conjLeft h => exact fst v G (logical L v G h)
  | .conjRight h => exact snd v G (logical L v G h)
  | .allIntro h => exact L.universal v G (logical L (S.extend v) G.up h)
  | .allElim t h => exact L.specialize v G t (logical L v G h)
  | .exElim h r => exact L.eliminate v G (logical L v G h) (logical L (S.extend v) G.up r)

def classicalRow (ctx : Proof Δ (envOk w g)) (ha : Proof Δ (well w a))
    (hb : Proof Δ (well w b)) :
    Row Δ w g (arrow (arrow (arrow a b) a) a) := by
  let t := arrow (arrow (arrow a b) a) a
  have r := goalAt (Δ := Δ) Base.proofStep w g t 10 .zero
  have l := secondEq r
  have s := secondEq (firstEq (firstEq r))
  exact ⟨_,leafRow (j := 10) (by decide) rfl ctx (arrowOk (arrowOk (arrowOk ha hb) ha) ha)
    (arrowEq (arrowEq (arrowEq l s) l) l)⟩

def replacementRow (L : Binders S) (v : S.Valid e w) (G : Ambient Δ w)
    {x y : Term m} (X : Formula (m+1)) (h : Output C e G Γ (.eq x y))
    (l : Output C e G Γ (X.instantiate x)) : Output C e G Γ (X.instantiate y) := by
  have out := L.inst v X y
  have ok := Translation.moveWell out.symmEq (S.syntaxOk v (X.instantiate y))
  exact Row.cast ⟨_,replaceRow (S.env v (G.valid 0) Γ) (S.syntaxOk (S.extend v) X)
    ok h.check (Row.cast l (L.inst v X x)).check⟩ out.symmEq

end TimeTravelZF.Arithmetic.Certificate.Template
