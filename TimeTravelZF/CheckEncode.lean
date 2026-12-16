import TimeTravelZF.CheckClash

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs
open Script.Scan Anchor Lowering Exit Reindex Placement Funding
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

namespace Annotation

def encode (y z j b c u v k l w d : Term n) :=
  pair y (pair z (pair j (pair b (pair c (pair u (pair v (pair k (pair l (pair w (d))))))))))

def schema : Formula 13 := Denials.usable (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11) (.var 12)

theorem schemaFree : QuantifierFree schema := by
  repeat' first | apply QuantifierFree.conj | exact .eq _ _

def items (N p s y z j b c u v k f l : Term n) : Fin 13 → Term n :=
  Fin.cases N (Fin.cases p (Fin.cases s (Fin.cases y (Fin.cases z (Fin.cases j (Fin.cases b (Fin.cases c (Fin.cases u (Fin.cases v (Fin.cases k (Fin.cases f (Fin.cases l (Fin.elim0)))))))))))))

set_option maxHeartbeats 800000 in
theorem unfoldItems (N p s y z j b c u v k f l : Term n) :
    schema.subst (items N p s y z j b c u v k f l) = Denials.usable N p s y z j b c u v k f l := by
  simp only [schema,items,Denials.usable,Denials.record,Denials.live,Denials.held,Travel.slot,
    tableAt,compiledTable,part,tailAt,entries,drop,cat,Internal.lower,required,cost,reserve,plus,
    depth,demand,summary,width,dots,same,graph,stamp,credit,history,snoc,size,push,fst,snd,pair,
    Formula.subst,Term.subst_unary,Term.subst_binary,Term.subst_zero,Term.subst_one,Term.numeral,
    Term.subst,Fin.cases_zero]
  rfl

def transport {m : Nat} {A : Formula m} (free : QuantifierFree A) {σ τ : Fin m → Term n}
    (e : ∀ i, Proof Δ (.eq (σ i) (τ i))) (h : Proof Δ (A.subst σ)) :
    Proof Δ (A.subst τ) :=
  (Test.correct τ free).take ((Proof.replaceArgs (f := Test.code A)
    (.refl (.app (Test.code A) σ)) e).symmEq.eqTrans ((Test.correct σ free).give h))

def head {a b c : Term n} (e : Proof Δ (.eq a (pair b c))) :
    Proof Δ (.eq (fst a) b) := (mapOne .leftCode e).eqTrans (pairFields.left _ _)

def tail {a b c : Term n} (e : Proof Δ (.eq a (pair b c))) :
    Proof Δ (.eq (snd a) c) := (mapOne .rightCode e).eqTrans (pairFields.right _ _)

def consEq {m : Nat} {σ τ : Fin m → Term n} (h : Proof Δ (.eq x y))
    (rest : ∀ i, Proof Δ (.eq (σ i) (τ i))) (i : Fin (m+1)) :
    Proof Δ (.eq (Fin.cases x σ i) (Fin.cases y τ i)) :=
  Fin.cases h rest i

def construct (w d : Term n) (h : Proof Δ (Denials.usable N p s y z j b c u v k f l)) :
    Proof Δ (claim N p s f (denial y z (Exit.branch k w) d) (encode y z j b c u v k l w d)) := by
  let ann := encode y z j b c u v k l w d
  have e0 := Proof.refl (Δ := Δ) ann
  have e1 := tail e0
  have e2 := tail e1
  have e3 := tail e2
  have e4 := tail e3
  have e5 := tail e4
  have e6 := tail e5
  have e7 := tail e6
  have e8 := tail e7
  have e9 := tail e8
  have e10 := tail e9
  have br := mapTwo branchCode (head e7) (head e9)
  have payload := mapTwo .pairCode br e10
  have code := mapTwo .nodeCode (.refl (.numeral 6))
    (mapTwo .pairCode (head e0) (mapTwo .pairCode (head e1) payload))
  refine .conjIntro code.symmEq ?_
  rw [← unfoldItems] at h ⊢
  refine transport schemaFree ?_ h
  exact consEq (.refl _) (consEq (.refl _) (consEq (.refl _)
    (consEq (head e0).symmEq (consEq (head e1).symmEq (consEq (head e2).symmEq
    (consEq (head e3).symmEq (consEq (head e4).symmEq (consEq (head e5).symmEq
    (consEq (head e6).symmEq (consEq (head e7).symmEq (consEq (.refl _)
    (consEq (head e8).symmEq (fun i => Fin.elim0 i)))))))))))))

end Annotation

end TreeScan.Travel.Inputs

end TimeTravelZF.Aux.Replay.Numeric.Internal
