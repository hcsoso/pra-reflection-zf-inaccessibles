import TimeTravelZF.CertificateLinkProof

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Projected
open Program Stopping Coding Indexed PRLogic Scan.MP
open Target (choose c unary binary raw l r rawAt previous previousL previousR choice
  cEq unaryEq binaryEq)
open ClaimCode (read readEq projectAt)
open Aux.Replay.Numeric.Internal.TreeScan.Travel (fst snd)

def v (d i : Nat) := if i < d then node 0 i else read.eval (two (i-d) d)
def variableP := ifLt raw W (nodeCode.apply₂ (.zero 2) raw) (read.apply₂ (sub.apply₂ raw W) W)
def termStep :=
  choose 0 variableP (choose 1 (c Base.Equations.literal)
    (choose 2 (unary (program .succ) (fetch raw W))
      (choose 3 (binary (program .add) (fetch l W) (fetch r W))
        (binary (program .mul) (fetch l W) (fetch r W)))))
def termP := scan termStep
def T (x d : Nat) := atKey termStep x d

theorem termNode (i x d : Nat) :
    T (node i x) d =
      if i = 0 then v d x else if i = 1 then Base.Equations.literal
      else if i = 2 then TI.unaryApp (program .succ) (T x d)
      else TI.binaryApp (if i = 3 then program .add else program .mul)
        (T (unpair x).1 d) (T (unpair x).2 d) := by
  obtain ⟨a,b,rfl⟩ : ∃ a b, x = Coding.pair a b := ⟨_,_,(pair_unpair _).symm⟩
  have u : variableP.eval (env termStep (node i (Coding.pair a b)) d) =
      v d (Coding.pair a b) := by
    unfold variableP
    rw [eval_ifLt,app₂,eval_nodeCode,app₂,app₂,eval_sub,rawAt,width,Symbol.zeroEval]
    rfl
  rw [T,evalScan]
  change (choose 0 variableP (choose 1 _ (choose 2 _ (choose 3 _ _)))).eval
    (env termStep _ _) = _
  rw [choice,choice,choice,choice,u,cEq,unaryEq,binaryEq,binaryEq,
    previous,previousL,previousR,unpair_pair]
  by_cases e : i = 3 <;> simp only [e,↓reduceIte,T]

variable {n d : Nat} {xs : List (Term n)}
def Slots (xs : List (Term n)) (d : Nat) :=
  ∀ i, i < xs.length → term (xs.getD i .zero) = v d i

theorem termEq (ok : Slots xs d) (t : Signed.Term) (lt : t.arity ≤ xs.length) :
    T t.code d = term (NumberTerms.expr xs t) := by
  induction t with
  | var i => simp only [Signed.Term.code,termNode,↓reduceIte]; exact (ok i lt).symm
  | zero => simp only [Signed.Term.code,termNode,↓reduceIte,reduceCtorEq]; rfl
  | succ t ih => simp only [Signed.Term.code,termNode,↓reduceIte,reduceCtorEq,ih lt]; rfl
  | add x y l r | mul x y l r =>
    rw [Signed.Term.arity] at lt
    simp only [Signed.Term.code,termNode,reduceCtorEq,↓reduceIte,unpair_pair,l (Nat.le_trans (Nat.le_max_left _ _) lt),
      r (Nat.le_trans (Nat.le_max_right _ _) lt)]
    rfl


theorem pathRise {m : Nat} (x : Term m) (i : Nat) :
    (projectAt x i).rename Fin.succ = projectAt (x.rename Fin.succ) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change (snd (projectAt x i)).rename Fin.succ = snd (projectAt _ i)
    rw [snd,Term.rename_unary,ih]
    rfl

theorem shiftRead (h : d < n) (i : Nat) :
    Shift.T (read.eval (two i d)) 0 = read.eval (two i (d+1)) := by
  let j : Fin n := ⟨d,h⟩
  have e := readEq j i
  have g := readEq j.succ i
  refine (congrArg (fun a => Shift.T a 0) e).trans (Eq.trans ?_ g.symm)
  rw [Shift.mapTerm,Shift.zeroInsert,fst,Term.rename_unary,pathRise]
  rfl

theorem slotsUnder (ok : Slots xs d) (h : d < n) : Slots (NumberTerms.under xs) (d+1) := by
  intro i lt
  cases i with
  | zero => simp [NumberTerms.under,List.getD,term,v]
  | succ i =>
    simp only [NumberTerms.under,List.length_cons,List.length_map,Nat.succ_lt_succ_iff] at lt
    have e := ok i lt
    simp only [List.getD,List.getElem?_eq_getElem lt,Option.getD_some] at e
    have mem : i < (xs.map (Term.rename Fin.succ)).length := by simpa using lt
    simp only [NumberTerms.under,List.getD,List.getElem?_cons_succ,List.getElem?_eq_getElem mem,
      Option.getD_some,List.getElem_map]
    change term (Term.rename Fin.succ xs[i]) = _
    rw [← Shift.zeroInsert n,← Shift.mapTerm,e]
    simp only [v,Nat.succ_lt_succ_iff,Nat.succ_sub_succ_eq_sub]
    split
    · rw [Shift.varValue]; simp
    · exact shiftRead h _

end TimeTravelZF.Arithmetic.Certificate.Projected