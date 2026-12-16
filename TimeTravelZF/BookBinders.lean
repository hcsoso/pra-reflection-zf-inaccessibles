import TimeTravelZF.BookEncode

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Library
open Script.Scan Lowering
variable {x g l r : Term n} {R : Formula n}
namespace Encode
open Source.Quote
variable {a b c d : Term n} {f h u v : Program 2}
def lowerWitnessN (a g l : Term n) :
    Proof Δ (.eq (lowered (unaryCell 8 a g l)) (unaryCell 8 a g (lowered l))) := by
  have h := lowerFields (Δ := Δ) .one (tagTerm 8 a) g l .zero
  have key := (firstEq h.op).eqTrans (headEq (.numeral 8) a)
  have keep := buildCell 1 h.op h.ctx h.left (numeralEquation _ 0)
  exact (lowerOne _ _ _).eqTrans (skipLt 5 3 _ key (skipLt 6 2 _ key (skipLt 7 1 _ key
    (skipLt 8 0 _ key (takeLt 8 _ key keep)))))

def lowerNum {p g l b : Term n} (h : Proof Δ (.eq (ctx (lowered l)) (deniedCtx b g))) :
    Proof Δ (.eq (lowered (unaryCell 9 p g l)) (cutCell b g (unaryCell 9 p (push b g) (clashCell b (deniedCtx b (push b g)))) (lowered l))) := by
  let xs := lowerArgs (unaryCell 9 p g l)
  have f := lowerFields (Δ := Δ) .one (tagTerm 9 p) g l .zero
  have tag := (firstEq f.op).eqTrans (headEq (.numeral 9) p)
  have c := (unaryComp .rightCode _ xs (unaryComp .rightCode _ xs (firstEq f.left))).eqTrans h
  have v := (firstEq c).eqTrans (headEq (tagTerm 8 b) g)
  have a := (moreEq v).eqTrans (tailEq _ _)
  have ga := binaryComp .nodeCode _ _ xs a f.ctx
  have z := numeralEquation (Δ := Δ) xs 0
  have leaf := buildCell 0 (fixedEq 0 a) (binaryComp .nodeCode _ _ xs (fixedEq 8 a) ga) z z
  have u := buildCell 1 f.op ga leaf z
  exact (lowerOne _ _ _).eqTrans (skipLt 5 4 _ tag (skipLt 6 3 _ tag (skipLt 7 2 _ tag
    (skipLt 8 1 _ tag (skipLt 9 0 _ tag (buildCell 3 (fixedEq 2 a) f.ctx u f.left))))))

def denied (t : Tree) (A : F) (Γ : Ctx) :
    Proof Δ (.eq (ctx (lowered (raw t (A.neg :: Γ))))
      (deniedCtx (val (form A)) (val (Source.Quote.contextP Γ)))) :=
  (lowerContext _).eqTrans ((Stock.addressContext t (A.neg :: Γ) .zero .zero).eqTrans
    (cons (tag 8 (ident (form A))) (ident (Source.Quote.contextP Γ))))
end Encode
end TreeScan.Library

end TimeTravelZF.Aux.Replay.Numeric.Internal
