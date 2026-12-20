import TimeTravelZF.CertificateInstance

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.TI
open Program Stopping Coding Scan Scan.MP PRLogic HistoryInduction
open Aux.Replay.Numeric.Internal (gate)

def header : Program 1 := lhs (.proj 0)
def width := lhs header
def hypotheses := lhs (rhs header)
def budget := lhs (rhs (.proj 0 : Program 1))
def property := rhs (rhs (.proj 0 : Program 1))
def one := constNat 1 1
def frame (u : Program 2) := nodeCode.apply₂ width
  (nodeCode.apply₂ hypotheses (u.apply₂ budget property))
def rebuild (u : Program 2) := nodeCode.apply₂ (frame u) (nodeCode.apply₂ budget property)
def run (env termTest formTest u : Program 2) := gate (.proj 0) (rebuild u)
  (gate (env.apply₂ hypotheses width) one
    (gate (termTest.apply₂ budget width) one
      (gate (formTest.apply₂ property (succ.apply₁ width)) one (frame u))))

def check := run Context.valid Expression.valid Sentence.valid

def size (z : Nat) := fstN (fstN z)
def ctx (z : Nat) := fstN (sndN (fstN z))
def price (z : Nat) := fstN (sndN z)
def prop (z : Nat) := sndN (sndN z)
def row (u : Program 2) (z : Nat) :=
  node (size z) (node (ctx z) (u.eval (two (price z) (prop z))))
def full (u : Program 2) (z : Nat) := node (row u z) (node (price z) (prop z))

theorem frameEval (u : Program 2) (z : Nat) :
    (frame u).eval (Fin.cases z Fin.elim0) = row u z := by
  simp only [frame,app₂,eval_nodeCode,width,hypotheses,budget,property,
    header,lhsValue,rhsValue,project,Fin.cases_zero]
  rfl

theorem successor (t : Program 1) (ρ : Fin 1 → Nat) :
    (Program.succ.apply₁ t).eval ρ = t.eval ρ + 1 := rfl

theorem runEval (env termTest formTest u : Program 2) (z : Nat) :
    (run env termTest formTest u).eval (Fin.cases z Fin.elim0) =
      if z = full u z then
        if env.eval (two (ctx z) (size z)) = 1 then
          if termTest.eval (two (price z) (size z)) = 1 then
            if formTest.eval (two (prop z) (size z+1)) = 1 then row u z else 0
          else 0
        else 0
      else 0 := by
  simp only [run,gateValue,rebuild,app₂,eval_nodeCode,frameEval,width,hypotheses,budget,
    property,header,lhsValue,rhsValue,project,Fin.cases_zero,one,eval_constNat,successor]
  rfl

theorem checkEval (u : Program 2) (z : Nat) :
    (check u).eval (Fin.cases z Fin.elim0) =
      if z = full u z then
        if Context.V (ctx z) (size z) = 1 then
          if Expression.V (price z) (size z) = 1 then
            if Sentence.V (prop z) (size z+1) = 1 then row u z else 0
          else 0
        else 0
      else 0 := runEval _ _ _ _ _

def payload {n : Nat} (L : Language) (Γ : List (Formula n)) (D : Family n) :=
  node (sequent Γ (instanceFor L D)) (node (term D.budgetPred) (formula D.property))

theorem complete {n : Nat} (L : Language) (Γ : List (Formula n)) (D : Family n) :
    (check (build L)).eval (Fin.cases (payload L Γ D) Fin.elim0) = sequent Γ (instanceFor L D) := by
  rw [checkEval]
  simp only [full,row,size,ctx,price,prop,payload,sequent,fstNode,sndNode,
    Context.forward,Expression.forward,Sentence.forward,buildEval,instanceCode,↓reduceIte]

theorem sound (L : Language) (z : Nat) :
    let s := (check (build L)).eval (Fin.cases z Fin.elim0)
    s = 0 ∨ Represents L (node 1 z) s := by
  dsimp only
  rw [checkEval]
  split
  rotate_left
  · exact .inl rfl
  next e =>
    split
    rotate_left
    · exact .inl rfl
    next env =>
      split
      rotate_left
      · exact .inl rfl
      next val =>
        split
        rotate_left
        · exact .inl rfl
        next form =>
          obtain ⟨Γ,hΓ⟩ := Context.invert _ _ env
          obtain ⟨b,hb⟩ := (Expression.invert _).1 _ val
          obtain ⟨A,hA⟩ := Sentence.invert _ _ form
          let D : Family (size z) := ⟨b,A⟩
          have s : row (build L) z = sequent Γ (instanceFor L D) := by
            rw [row,hΓ,hb,hA,buildEval]
            exact congrArg (fun a => node (size z) (node (context Γ) a)) (instanceCode L D)
          have enc : z = payload L Γ D := e.trans (by rw [full,s,hb,hA]; rfl)
          exact .inr ⟨_,Γ,_,.ti D,congrArg (node 1) enc,s⟩

def rules (L : Language) (base : Program 1) : Rules := ⟨base,check (build L),Shift.scope⟩

theorem exactOfBase (L : Language) (base : Program 1)
    (soundBase : ∀ x, let s := base.eval (Fin.cases x Fin.elim0)
      s = 0 ∨ Represents L (node 0 x) s)
    (completeBase : ∀ {n : Nat} {Γ : List (Formula n)} {A : Formula n} (h : PRA.Proof Γ A),
      base.eval (Fin.cases (node (sequent Γ A) (arithmetic h)) Fin.elim0) = sequent Γ A) :
    Rules.Exact L (rules L base) :=
  ⟨soundBase,completeBase,sound L,fun Γ D => complete L Γ D,Shift.scopeIff⟩

end TimeTravelZF.Arithmetic.Certificate.TI