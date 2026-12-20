import TimeTravelZF.CertificateScope

/-! Calculate the precise open history-induction axiom. In the extension
clause the new history stays at slot zero while the outer one takes slot
one. A shift at cutoff one therefore acts on the member formula. -/
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.TI
open Program Stopping Coding Scan.MP PRLogic HistoryInduction
variable {n : Nat}

def unaryApp (f t : Nat) := node 1 (node 1 (node f (node t 0)))
def binaryApp (f x y : Nat) := node 1 (node 2 (node f (node x (node y 0))))
def varCode (i : Nat) := node 0 i
def unitCode := term (Term.one : Term 0)
def isOne (x : Nat) := node 1 (node x unitCode)
def andCode (x y : Nat) := node 2 (node x y)
def impl (x y : Nat) := node 3 (node x y)
def someCode (x : Nat) := node 5 x
def memCode (L : Language) (b a : Nat) :=
  andCode (isOne (binaryApp (program L.legal)
    (unaryApp (program .succ) (Shift.T b 0)) (varCode 0))) a
def extensionCode (L : Language) (m : Nat) :=
  someCode (andCode (isOne (binaryApp (program L.proper) (varCode 1) (varCode 0))) (Shift.F m 1))
def axiomCode (L : Language) (b a : Nat) :=
  let m := memCode L b a
  impl (someCode m) (someCode (andCode m (impl (extensionCode L m) (node 0 0))))

theorem memberCode (L : Language) (D : Family n) :
    memCode L (term D.budgetPred) (formula D.property) = formula (member L D) := by
  rw [memCode,Shift.mapTerm,Shift.zeroInsert]
  rfl

theorem skipHistory (n : Nat) :
    Shift.insert (n+1) 1 = Fin.cases 0 (fun i : Fin n => i.succ.succ) := by
  rw [← Shift.under n 0,Shift.zeroInsert]

theorem moreCode (L : Language) (D : Family n) :
    extensionCode L (formula (member L D)) = formula (more L D) := by
  rw [extensionCode,Shift.mapFormula,skipHistory]
  rfl

theorem instanceCode (L : Language) (D : Family n) :
    axiomCode L (term D.budgetPred) (formula D.property) = formula (instanceFor L D) := by
  simp only [axiomCode,memberCode,moreCode]
  rfl

abbrev P := Program 2
def c (j : Nat) : P := constNat 2 j
def join (x y : P) := nodeCode.apply₂ x y
def bin (tag : Nat) (x y : P) := join (c tag) (join x y)
def existsP (x : P) := join (c 5) x
def memberP (L : Language) :=
  let shifted := Shift.expr.apply₂ (.proj 0) (c 0)
  let next := join (c 1) (join (c 1) (join (c (program .succ)) (join shifted (c 0))))
  let legal := join (c 1) (join (c 2) (join (c (program L.legal))
    (join next (join (c (varCode 0)) (c 0)))))
  bin 2 (bin 1 legal (c unitCode)) (.proj 1)
def moreP (L : Language) :=
  existsP (bin 2 (c (isOne (binaryApp (program L.proper) (varCode 1) (varCode 0))))
    (Shift.form.apply₂ (memberP L) (c 1)))
def build (L : Language) :=
  bin 3 (existsP (memberP L))
    (existsP (bin 2 (memberP L) (bin 3 (moreP L) (c (node 0 0)))))

theorem joinEval (x y : P) (ρ : Fin 2 → Nat) : (join x y).eval ρ = node (x.eval ρ) (y.eval ρ) :=
  eval_nodeCode _ _
theorem cEval (i : Nat) (ρ : Fin 2 → Nat) : (c i).eval ρ = i := eval_constNat _ _
theorem memberEval (L : Language) (b a : Nat) :
    (memberP L).eval (two b a) = memCode L b a := by
  simp only [memberP,bin,joinEval,cEval,app₂,project,first₂,last₂]
  rfl
theorem moreEval (L : Language) (b a : Nat) :
    (moreP L).eval (two b a) = extensionCode L (memCode L b a) := by
  simp only [moreP,existsP,bin,joinEval,cEval,app₂,memberEval]
  rfl
theorem buildEval (L : Language) (b a : Nat) :
    (build L).eval (two b a) = axiomCode L b a := by
  simp only [build,existsP,bin,joinEval,cEval,moreEval,memberEval]
  rfl

end TimeTravelZF.Arithmetic.Certificate.TI