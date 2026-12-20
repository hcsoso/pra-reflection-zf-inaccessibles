import TimeTravelZF.CertificateRootCut

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.DenialCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}

open Inaccessible.Induction.Transfer TreeScan
open TreeScan.Library.Encode (val)
abbrev P := Program 2

def tagCode (i u : Nat) := TI.binaryApp (program .nodeCode) (Target.N i) u
def pairCodeOf := TI.binaryApp (program .pairCode)
def tagged (i : Nat) (u : P) := Target.binary (program .nodeCode) (Target.c (Target.N i)) u
def paired := Target.binary (program .pairCode)
theorem taggedEq (i : Nat) (u : P) (ρ : Fin 2 → Nat) :
    (tagged i u).eval ρ = tagCode i (u.eval ρ) := by rw [tagged,Target.binaryEq,cEq]; rfl
theorem pairedEq (u v : P) (ρ : Fin 2 → Nat) :
    (paired u v).eval ρ = pairCodeOf (u.eval ρ) (v.eval ρ) := Target.binaryEq _ _ _ _
theorem tagEq (i : Nat) (u : Term n) :
    tagCode i (term u) = term (tagTerm i u) := by
  rw [tagCode,Target.numeralEq i n]
  rfl
theorem joinEq (i : Nat) (u v : Term n) :
    tagCode i (pairCodeOf (term u) (term v)) = term (joinCode i u v) :=
  tagEq i (.binary .pairCode u v)

def bound (x : P) :=
  Target.wrapP 1 (Target.wrapP 2 (Target.pair
    (SourceProgram.tagged 0 (SourceProgram.literal.apply₁ x))
    (Target.pair (Target.c Base.Equations.literal)
      (Target.pair (Target.c Base.Equations.literal) (Target.c 0)))))
def free (x d : P) := Target.unary (program Literal.program)
  (Target.wrapP 0 (succ.apply₁ (sub.apply₂ x d)))
def variableP := ifLt Target.raw W (bound Target.raw) (free Target.raw W)
def variableCode (j d : Nat) :=
  if j < d then TI.binaryApp (program (Source.Quote.num (.var j)))
    Base.Equations.literal Base.Equations.literal
  else TI.unaryApp (program Literal.program) (node 0 (j-d+1))

theorem boundEq (x : P) (ρ : Fin 2 → Nat) :
    (bound x).eval ρ = TI.binaryApp (program (Source.Quote.num (.var (x.eval ρ))))
      Base.Equations.literal Base.Equations.literal := by
  simp only [bound,wrapEq,pairEq,SourceProgram.taggedEq,app₁,SourceProgram.literalEq,
    SourceProgram.tagEq,cEq]
  rfl

theorem variableEq (ρ : Fin 2 → Nat) :
    variableP.eval ρ = variableCode (Target.raw.eval ρ) (W.eval ρ) := by
  rw [variableP,eval_ifLt,boundEq,free,Target.unaryEq,wrapEq,Symbol.succEval,app₂,eval_sub]
  rfl

theorem variableAt (m j d : Nat) (h : j < m+d) :
    variableCode j d = term (Specialize.plug (Reflection.variables m) d j) := by
  unfold variableCode Specialize.plug
  split
  · rfl
  · have l : j-d < (Reflection.variables m).length := by
      simp only [Reflection.variables,List.length_ofFn]
      omega
    rw [Specialize.argument,List.getElem?_eq_getElem l]
    simp only [Reflection.variables,List.getElem_ofFn]
    rfl

def termStep :=
  let pair := paired (fetch Target.l W) (fetch Target.r W)
  choose 0 variableP
    (choose 1 (tagged 1 (Target.c Base.Equations.literal))
      (choose 2 (tagged 2 (fetch Target.raw W))
        (choose 3 (tagged 3 pair) (tagged 4 pair))))
def termP := scan termStep
def T (x d : Nat) := atKey termStep x d

theorem termNode (i x d : Nat) :
    T (node i x) d =
      if i = 0 then variableCode x d
      else if i = 1 then tagCode 1 Base.Equations.literal
      else if i = 2 then tagCode 2 (T x d)
      else tagCode (if i = 3 then 3 else 4) (pairCodeOf (T (unpair x).1 d) (T (unpair x).2 d)) := by
  obtain ⟨a,b,rfl⟩ : ∃ a b, x = Coding.pair a b := ⟨_,_,(pair_unpair _).symm⟩
  unfold T
  rw [evalScan]
  change (choose 0 _ (choose 1 _ (choose 2 _ (choose 3 _ _)))).eval
    (Indexed.env termStep _ _) = _
  simp only [choice,taggedEq,pairedEq,cEq,variableEq,Target.rawAt,Indexed.width,previous,
    previousL,previousR,unpair_pair]
  by_cases e : i = 3 <;> simp only [e,↓reduceIte]

theorem termEq (m d : Nat) (t : Signed.Term) (h : t.arity ≤ m+d) :
    T t.code d = term (Specialize.term (Reflection.variables m) d (Aux.subTerm Signed.Term.var t)) := by
  induction t with
  | var i => simp only [Signed.Term.code,termNode,↓reduceIte]; exact variableAt m i d h
  | zero => simp only [Signed.Term.code,termNode,reduceCtorEq,↓reduceIte]; exact tagEq 1 (Term.zero (n := m+1))
  | succ a ih => simp only [Signed.Term.code,termNode,reduceCtorEq,↓reduceIte,ih h]; exact tagEq 2 _
  | add a b l r =>
    rw [Signed.Term.arity] at h
    simp only [Signed.Term.code,termNode,reduceCtorEq,↓reduceIte,unpair_pair,l (Nat.le_trans (Nat.le_max_left _ _) h),
      r (Nat.le_trans (Nat.le_max_right _ _) h)]
    exact joinEq 3 _ _
  | mul a b l r =>
    rw [Signed.Term.arity] at h
    simp only [Signed.Term.code,termNode,reduceCtorEq,↓reduceIte,unpair_pair,l (Nat.le_trans (Nat.le_max_left _ _) h),
      r (Nat.le_trans (Nat.le_max_right _ _) h)]
    exact joinEq 4 _ _

end TimeTravelZF.Arithmetic.Certificate.DenialCode