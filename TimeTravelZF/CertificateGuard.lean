import TimeTravelZF.CertificateBase

/-! Check a complete sequent before dispatching any arithmetic rule.
Each callback returns one on success. The table stores the certified
sequent, so elimination rules also recover their intermediate formulas. -/
set_option autoImplicit false
set_option maxHeartbeats 20000
namespace TimeTravelZF.Arithmetic.Certificate.Base
open PRLogic Program Stopping Coding Scan Scan.MP
open Aux.Replay.Numeric.Internal (gate)

abbrev P := Program 2
def current : P := .proj 0
def header := lhs current
def width := lhs header
def ctx := lhs (rhs header)
def goal := rhs (rhs header)
def tag := lhs (rhs current)
def data := rhs (rhs current)
def yes := constNat 2 1
def stack (x y : P) := nodeCode.apply₂ x y
def tagNode (i : Nat) (x : P) := stack (constNat 2 i) x
def expect (x y : P) := gate x y yes

def guardP (cv fv test : P) :=
  let row := stack width (stack ctx goal)
  let shape := stack row (stack tag data)
  gate current shape (gate (cv.apply₂ ctx width) yes
    (gate (fv.apply₂ goal width) yes (gate test yes header)))

def guard (test : P) := guardP Context.valid Sentence.valid test
def env (s : P) (p : Nat) := two p ((table s).eval (Fin.cases p Fin.elim0))
def out (s : P) (p : Nat) := (course s).eval (Fin.cases p Fin.elim0)
def W (p : Nat) := fstN (fstN p)
def G (p : Nat) := fstN (sndN (fstN p))
def A (p : Nat) := sndN (sndN (fstN p))
def J (p : Nat) := fstN (sndN p)
def D (p : Nat) := sndN (sndN p)
def shape (p : Nat) := node (node (W p) (node (G p) (A p))) (node (J p) (D p))

theorem guardValue (cv fv test s : P) (p : Nat) :
    (guardP cv fv test).eval (env s p) =
      if p = shape p then
        if cv.eval (two (G p) (W p)) = 1 then
          if fv.eval (two (A p) (W p)) = 1 then
            if test.eval (env s p) = 1 then fstN p else 0
          else 0
        else 0
      else 0 := by
  simp only [guardP,gateValue,stack,app₂,eval_nodeCode,width,ctx,goal,header,tag,data,
    current,lhsValue,rhsValue,yes,eval_constNat,project,env,first₂]
  rfl

theorem run (test : P) (p : Nat) :
    out (guard test) p =
      if p = shape p then
        if Context.V (G p) (W p) = 1 then
          if Sentence.V (A p) (W p) = 1 then
            if test.eval (env (guard test) p) = 1 then fstN p else 0
          else 0
        else 0
      else 0 :=
  (eval_course (guard test) p).trans (guardValue Context.valid Sentence.valid test (guard test) p)

variable {n : Nat} {Γ : List (Formula n)} {B : Formula n} {test s : P}

theorem onRow (test : P) (j d : Nat) :
    out (guard test) (annotated Γ B j d) =
    if test.eval (env (guard test) (annotated Γ B j d)) = 1 then sequent Γ B else 0 := by
  rw [run]
  simp only [shape,W,G,A,J,D,annotated,sequent,fstNode,sndNode,
    Context.forward,Sentence.forward,↓reduceIte]
  rfl

def Before (s : P) (p : Nat) := ∀ q, q < p → Good q (out s q)
def Local (test : P) := ∀ {n : Nat} (Γ : List (Formula n)) (B : Formula n) (j d : Nat),
  let p := annotated Γ B j d
  Before (guard test) p → test.eval (env (guard test) p) = 1 → Derives p Γ B

theorem soundOfLocal (h : Local test) : sound (guard test) := by
  intro p
  change Good p (out (guard test) p)
  induction p using Nat.strongRecOn with
  | ind p ih =>
    rw [run]
    split
    rotate_left
    · exact .inl rfl
    next eq =>
      split
      rotate_left
      · exact .inl rfl
      next cv =>
        split
        rotate_left
        · exact .inl rfl
        next fv =>
          split
          rotate_left
          · exact .inl rfl
          next hit =>
            obtain ⟨Γ,c⟩ := Context.invert _ _ cv
            obtain ⟨B,f⟩ := Sentence.invert _ _ fv
            have e : p = annotated Γ B (J p) (D p) :=
              eq.trans (by rw [shape,c,f]; rfl)
            have localStep := h Γ B (J p) (D p)
            dsimp only at localStep
            rw [← e] at localStep
            exact .inr ⟨_,Γ,B,by exact (splitNode ((fields p (by
              intro z
              exact node_ne_nil _ _ (e.symm.trans z))).symm.trans e)).1,localStep ih hit⟩

theorem emit {j d : Nat}
    (hit : test.eval (env (guard test) (annotated Γ B j d)) = 1) :
    out (guard test) (annotated Γ B j d) = sequent Γ B := by
  rw [onRow,hit]
  simp only [↓reduceIte]

theorem child {p q : Nat} (ih : Before s p) (lt : q < p)
    (h : out s q = sequent Γ B) : Derives q Γ B := by
  have u := ih q lt
  rw [h] at u
  rcases u with fail | ok
  · exact False.elim (node_ne_nil _ _ fail)
  exact recover ok

end TimeTravelZF.Arithmetic.Certificate.Base