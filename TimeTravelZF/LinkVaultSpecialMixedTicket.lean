import TimeTravelZF.LinkVaultSpecialMixedWrite

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
namespace Vault
variable {vault ident : Term n}
namespace Special
variable {frame deps kind key : Term n}
namespace Mixed
variable {gate : Program 1} {zs shelf : Term n}
/-- The page width is needed even when the continuation has no ordinary
proof address. Only proof returns use the proof table and subtree bounds. -/
def useAt (N p s y z j b c u v k f l : Term n) :=
  Formula.conj (.eq (width u) (.unary .succ j))
    (.conj (.imp (nonzeroTerm l) (Denials.record N p u j k f l))
      (Denials.live N s y z j b c u v f))

def payload (t : Term n) := Travel.denial (keyDot t) (markDot t) (frameFor t) (Annotation.deps t)
def ticket (N p s f x t : Term n) :=
  Formula.conj (.eq x (payload t))
    (useAt N p s (keyDot t) (markDot t) (origin t) (keyData t) (markData t)
      (Annotation.page t) (Annotation.pivot t) (counter t) f (Annotation.left t))

def schema : Formula 13 := useAt (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11) (.var 12)

theorem schemaFree : QuantifierFree schema := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .falsum | exact .eq _ _

def items (N p s y z j b c u v k f l : Term n) : Fin 13 → Term n :=
  Fin.cases N (Fin.cases p (Fin.cases s (Fin.cases y (Fin.cases z (Fin.cases j (Fin.cases b (Fin.cases c (Fin.cases u (Fin.cases v (Fin.cases k (Fin.cases f (Fin.cases l (Fin.elim0)))))))))))))

set_option maxHeartbeats 800000 in
theorem unfoldItems (N p s y z j b c u v k f l : Term n) :
    schema.subst (items N p s y z j b c u v k f l) = useAt N p s y z j b c u v k f l := by
  simp only [schema,items,useAt,nonzeroTerm,Formula.neg,Denials.record,Denials.live,Denials.held,Travel.slot,
    tableAt,compiledTable,part,tailAt,entries,drop,cat,Internal.lower,required,cost,reserve,plus,
    depth,demand,summary,width,dots,same,graph,stamp,credit,history,snoc,size,push,fst,snd,pair,
    Formula.subst,Term.subst_unary,Term.subst_binary,Term.subst_zero,Term.subst_one,Term.numeral,
    Term.subst,Fin.cases_zero]
  rfl

def construct (w d : Term n) (h : Proof Δ (useAt N p s y z j b c u v k f l)) :
    Proof Δ (ticket N p s f (denial y z (dest l k w) d) (Annotation.encode y z j b c u v k l w d)) := by
  let ann := Annotation.encode y z j b c u v k l w d
  have e0 := Proof.refl (Δ := Δ) ann
  have e1 := Annotation.tail e0
  have e2 := Annotation.tail e1
  have e3 := Annotation.tail e2
  have e4 := Annotation.tail e3
  have e5 := Annotation.tail e4
  have e6 := Annotation.tail e5
  have e7 := Annotation.tail e6
  have e8 := Annotation.tail e7
  have e9 := Annotation.tail e8
  have e10 := Annotation.tail e9
  have br := mapThree .ifZero (Annotation.head e8) (Annotation.head e9)
    (mapTwo branchCode (Annotation.head e7) (Annotation.head e9))
  have payload := mapTwo .pairCode br e10
  have code := mapTwo .nodeCode (.refl (.numeral 6))
    (mapTwo .pairCode (Annotation.head e0) (mapTwo .pairCode (Annotation.head e1) payload))
  refine .conjIntro code.symmEq ?_
  rw [← unfoldItems] at h ⊢
  refine Annotation.transport schemaFree ?_ h
  exact consEq (.refl _) (consEq (.refl _) (consEq (.refl _)
    (consEq (Annotation.head e0).symmEq (consEq (Annotation.head e1).symmEq (consEq (Annotation.head e2).symmEq
    (consEq (Annotation.head e3).symmEq (consEq (Annotation.head e4).symmEq (consEq (Annotation.head e5).symmEq
    (consEq (Annotation.head e6).symmEq (consEq (Annotation.head e7).symmEq (consEq (.refl _)
    (consEq (Annotation.head e8).symmEq (fun i => Fin.elim0 i)))))))))))))
end Mixed
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
