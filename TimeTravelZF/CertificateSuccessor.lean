import TimeTravelZF.CertificateBasicLeaves
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Base
open PRLogic Program Stopping Coding Scan.MP
variable {n : Nat} {Γ : List (Formula n)} {s : P}

def successor (x : P) := tagNode 1 (tagNode 1 (tagNode (program .succ) (stack x (.zero 2))))
def notZeroTest :=
  let x := lhs (rhs (rhs (rhs (first (first goal)))))
  leafTest (binary 3 (binary 1 (successor x) (constNat 2 (term (Term.zero : Term 0))))
    (constNat 2 (node 0 0)))
def injectiveTest :=
  let x := first (second goal)
  let y := second (second goal)
  leafTest (binary 3 (binary 1 (successor x) (successor y)) (binary 1 x y))

theorem successorValue (x : P) (r : Fin 2 → Nat) :
    (successor x).eval r = TI.unaryApp (program .succ) (x.eval r) := by
  simp only [successor,tagValue,stackValue,Symbol.zeroEval,TI.unaryApp]

theorem succShape (t : Term n) {x : Nat}
    (e : term t = TI.unaryApp (program .succ) x) :
    ∃ z : Term n, t = .unary .succ z ∧ x = term z := by
  cases t with
  | var => have := (splitNode e).1; contradiction
  | @app m f xs =>
    rw [term,TI.unaryApp] at e
    obtain ⟨rfl,h⟩ := splitNode (splitNode e).2
    have fn := programUnique _ _ (splitNode h).1
    subst f
    have v := (splitNode h).2
    rw [vector] at v
    refine ⟨xs 0,?_,(splitNode v).1.symm⟩
    unfold Term.unary
    congr 1
    funext i
    exact Fin.cases rfl (fun j => Fin.elim0 j) i

theorem zeroTerm : term (Term.zero : Term n) = term (Term.zero : Term 0) := rfl

theorem safeNotZero : Safe 15 notZeroTest := by
  intro m Δ D f x _ hit
  unfold notZeroTest at hit
  obtain ⟨rfl,e⟩ := (leafPass _).mp hit
  simp only [binaryValue,successorValue,eval_constNat] at e
  obtain ⟨U,V,rfl,l,r⟩ := implicationShape D e
  have v := formulaUnique V .falsum r.symm
  subst V
  obtain ⟨t,u,rfl,a,b⟩ := equalityShape U l.symm
  have eq := termUnique u .zero (b.symm.trans zeroTerm.symm)
  subst u
  obtain ⟨z,rfl,_⟩ := succShape t a.symm
  exact ⟨.succNotZero z,rfl⟩

theorem safeInj : Safe 16 injectiveTest := by
  intro m Δ D f x _ hit
  unfold injectiveTest at hit
  obtain ⟨rfl,e⟩ := (leafPass _).mp hit
  simp only [binaryValue,successorValue] at e
  obtain ⟨U,V,rfl,l,r⟩ := implicationShape D e
  obtain ⟨t,u,rfl,a,b⟩ := equalityShape V r.symm
  rw [a,b] at l
  have eq := formulaUnique U (.eq (.unary .succ t) (.unary .succ u)) l.symm
  subst U
  exact ⟨.succInj t u,rfl⟩

theorem emitNotZero (x : Term n) :
    Pass notZeroTest s Γ (.imp (.eq (.unary .succ x) .zero) .falsum) 15 0 := by
  simp only [notZeroTest,leafPass,binaryValue,successorValue,eval_constNat,
    first,lhsValue,rhsValue,goalEval,formula,fstNode,sndNode]
  change True ∧ node 3 (node (node 1 (node (TI.unaryApp (program .succ) (term x))
    (term (Term.zero : Term n)))) (node 0 0)) =
      node 3 (node (node 1 (node (TI.unaryApp (program .succ)
        (fstN (sndN (sndN (sndN (TI.unaryApp (program .succ) (term x)))))))
        (term (Term.zero : Term 0)))) (node 0 0))
  simp only [TI.unaryApp,sndNode,fstNode]
  exact ⟨trivial,rfl⟩

theorem emitInj (x y : Term n) :
    Pass injectiveTest s Γ (.imp (.eq (.unary .succ x) (.unary .succ y)) (.eq x y)) 16 0 := by
  simp only [injectiveTest,leafPass,binaryValue,successorValue,
    first,second,lhsValue,rhsValue,goalEval,formula,fstNode,sndNode]
  exact ⟨trivial,rfl⟩

end TimeTravelZF.Arithmetic.Certificate.Base