import TimeTravelZF.TemplateRender

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Rename.Target
open Script.Scan

/-- Object renaming on the translated formulas and on prec, roof and
bank atoms. Tag 2 carries two object slots. In mixed formulas, only the
right field of a row is an object. Only tag 10 binds an object. -/
def step (s : Program 2) : Program 3 :=
  let l := leftCode.apply₁ body
  let r := rightCode.apply₁ body
  nodeCode.apply₂ tag
    (ifLt tag (constNat 3 3) (pairCode.apply₂ (actP s l) (actP s r))
      (ifLt tag (constNat 3 8)
        (ifLt tag (constNat 3 5) (actP s body)
          (ifLt tag (constNat 3 6) (pairCode.apply₂ l (actP s r)) body))
        (ifLt tag (constNat 3 9) (readAt body remaining)
          (ifLt tag (constNat 3 10)
            (pairCode.apply₂ (readAt l remaining) (readAt r remaining))
            (ifLt tag (constNat 3 11) (readAt body (pred.apply₁ remaining))
              (readAt body remaining))))))

def entry (s : Program 2) (a r k : Term n) :=
  Term.binary (paramCourse (step s)) (key a r) k
def args (s : Program 2) (a r k : Term n) := input (key a r)
  (.binary (paramTable (step s)) (key a r) k) k

def root (s : Program 2) (a r k : Term n) :
    Proof Δ (.eq (.app index (args s a r k)) (key a r)) :=
  .equation (.proj 0 (args s a r k))

def allowance (s : Program 2) (a r k : Term n) :
    Proof Δ (.eq (.app remaining (args s a r k)) r) :=
  (unaryComp .rightCode _ _ (root s a r k)).eqTrans (pairFields.right _ _)

def code (s : Program 2) (a r k : Term n) :
    Proof Δ (.eq (.app original (args s a r k)) a) :=
  (unaryComp .leftCode _ _ (root s a r k)).eqTrans (pairFields.left _ _)

def top (s : Program 2) (i : Nat) (a r k : Term n) :
    Proof Δ (.eq (.app tag (args s (tagTerm i a) r k)) (.numeral i)) :=
  (firstEq (code s _ r k)).eqTrans (headEq _ _)

def payload (s : Program 2) (i : Nat) (a r k : Term n) :
    Proof Δ (.eq (.app body (args s (tagTerm i a) r k)) a) :=
  (moreEq (code s _ r k)).eqTrans (tailEq _ _)

def read {s : Program 2} {a r k b t : Term n} {p q : Program 3}
    (hp : Proof Δ (.eq (.app p (args s a r k)) b))
    (hq : Proof Δ (.eq (.app q (args s a r k)) t))
    (lt : Proof Δ (Internal.lower (key a r) (.unary .succ (key b t)))) :
    Proof Δ (.eq (.app (readAt p q) (args s a r k)) (entry s b t k)) := by
  let xs := args s a r k
  exact (ternaryComp .readTable _ (.proj 1) _ xs (root s a r k) (.equation (.proj 1 xs))
    (binaryComp .pairCode _ _ xs hp hq)).eqTrans (paramRead (step s) k lt)

def actEq {s : Program 2} {a r k i : Term n} {p : Program 3}
    (h : Proof Δ (.eq (.app p (args s a r k)) i)) :
    Proof Δ (.eq (.app (actP s p) (args s a r k)) (act s k r i)) := by
  let xs := args s a r k
  have b : Proof Δ (.eq (.app env xs) k) := .equation (.proj 2 xs)
  exact ternaryComp (underBinders s) _ _ _ xs h
    (binaryComp .sub _ _ xs (unaryComp .leftCode _ xs b) (allowance s _ _ _))
    (unaryComp .rightCode _ xs b)

def choosePair (j : Nat) (lt : j < 3) {q : Nat} {xs : Fin q → Term n} {u a : Program q}
    (b : Program q) {v : Term n} (t : Proof Δ (.eq (.app u xs) (.numeral j)))
    (out : Proof Δ (.eq (.app a xs) v)) :
    Proof Δ (.eq (.app (ifLt u (constNat q 3) a b) xs) v) := by
  match j with
  | 0 =>
    have pos := (binaryComp .sub _ _ xs (numeralEquation xs 3) t).eqTrans (subZero _)
    exact takeSucc _ _ _ xs (i := .numeral 2) pos out
  | 1 =>
    have pos := (binaryComp .sub _ _ xs (numeralEquation xs 3) t).eqTrans
      ((mapTwo .sub (numeralSum 1 2).symmEq (.refl _)).eqTrans (cancelFirst _ _))
    exact takeSucc _ _ _ xs (i := .one) pos out
  | 2 => exact takeLt 2 _ t out
  | _+3 => exact False.elim (by omega)

def atPair (s : Program 2) (j : Nat) (lt : j < 3) (x y r k : Term n) :
    Proof Δ (.eq (entry s (joinCode j x y) r k)
      (joinCode j (act s k r x) (act s k r y))) := by
  let xs := args s (joinCode j x y) r k
  have t := top (Δ := Δ) s j (.binary .pairCode x y) r k
  have p := payload (Δ := Δ) s j (.binary .pairCode x y) r k
  have l := actEq ((unaryComp .leftCode _ xs p).eqTrans (pairFields.left x y))
  have u := actEq ((unaryComp .rightCode _ xs p).eqTrans (pairFields.right x y))
  have out := binaryComp .pairCode _ _ xs l u
  refine (courseEquation (step s) (key (joinCode j x y) r) k).eqTrans ?_
  unfold step
  exact binaryComp .nodeCode _ _ xs t (choosePair j lt _ t out)

def atAtom (s : Program 2) (j : Nat) (lt : j < 2) (x y r k : Term n) :
    Proof Δ (.eq (entry s (joinCode j x y) r k)
      (joinCode j (act s k r x) (act s k r y))) :=
  atPair s j (by omega) x y r k

def atPrec (s : Program 2) (x y r k : Term n) :
    Proof Δ (.eq (entry s (joinCode 2 x y) r k)
      (joinCode 2 (act s k r x) (act s k r y))) :=
  atPair s 2 (by decide) x y r k

def atNeg (s : Program 2) (a r k : Term n) (fit : Proof Δ (Internal.lower r (tagTerm 8 a))) :
    Proof Δ (.eq (entry s (tagTerm 8 a) r k) (tagTerm 8 (entry s a r k))) := by
  let xs := args s (tagTerm 8 a) r k
  have t := top (Δ := Δ) s 8 a r k
  have out := read (payload s 8 a r k) (allowance s _ r k) (sameLevel fit (bodySmaller _ _))
  refine (courseEquation (step s) (key (tagTerm 8 a) r) k).eqTrans ?_
  unfold step
  exact binaryComp .nodeCode _ _ xs t (skipLt 3 5 _ t (skipLt 8 0 _ t (takeLt 8 _ t out)))

def atJoin (s : Program 2) (a b r k : Term n) (fit : Proof Δ (Internal.lower r (targetJoin a b))) :
    Proof Δ (.eq (entry s (targetJoin a b) r k)
      (targetJoin (entry s a r k) (entry s b r k))) := by
  let xs := args s (targetJoin a b) r k
  have t := top (Δ := Δ) s 9 (.binary .pairCode a b) r k
  have p := payload (Δ := Δ) s 9 (.binary .pairCode a b) r k
  have l := (unaryComp .leftCode _ xs p).eqTrans (pairFields.left a b)
  have u := (unaryComp .rightCode _ xs p).eqTrans (pairFields.right a b)
  have ra := read l (allowance s _ r k) (sameLevel fit (leftSmaller _ _ _))
  have rb := read u (allowance s _ r k) (sameLevel fit (rightSmaller _ _ _))
  refine (courseEquation (step s) (key (targetJoin a b) r) k).eqTrans ?_
  unfold step
  exact binaryComp .nodeCode _ _ xs t (skipLt 3 6 _ t (skipLt 8 1 _ t (skipLt 9 0 _ t
    (takeLt 9 _ t (binaryComp .pairCode _ _ xs ra rb)))))

def atExists (s : Program 2) (a r k : Term n) (fit : Proof Δ (Internal.lower r (tagTerm 10 a))) :
    Proof Δ (.eq (entry s (tagTerm 10 a) r k)
      (tagTerm 10 (entry s a (.unary .pred r) k))) := by
  let xs := args s (tagTerm 10 a) r k
  have t := top (Δ := Δ) s 10 a r k
  have v := unaryComp (Δ := Δ) .pred remaining xs (allowance s _ r k)
  have out := read (payload s 10 a r k) v (underBinder fit (bodySmaller _ _))
  refine (courseEquation (step s) (key (tagTerm 10 a) r) k).eqTrans ?_
  unfold step
  exact binaryComp .nodeCode _ _ xs t (skipLt 3 7 _ t (skipLt 8 2 _ t (skipLt 9 1 _ t (skipLt 10 0 _ t (takeLt 10 _ t out)))))

def atRoof (s : Program 2) (a r k : Term n) :
    Proof Δ (.eq (entry s (tagTerm 3 a) r k) (tagTerm 3 (act s k r a))) := by
  let xs := args s (tagTerm 3 a) r k
  have t := top (Δ := Δ) s 3 a r k
  have out := actEq (payload (Δ := Δ) s 3 a r k)
  have pos := (binaryComp .sub _ _ xs (numeralEquation xs 8) t).eqTrans
    ((mapTwo .sub (numeralSum 3 5).symmEq (.refl _)).eqTrans (cancelFirst _ _))
  have low := (binaryComp .sub _ _ xs (numeralEquation xs 5) t).eqTrans
    ((mapTwo .sub (numeralSum 3 2).symmEq (.refl _)).eqTrans (cancelFirst _ _))
  refine (courseEquation (step s) (key (tagTerm 3 a) r) k).eqTrans ?_
  unfold step
  exact binaryComp .nodeCode _ _ xs t (skipLt 3 0 _ t
    (takeSucc _ _ _ xs (i := .numeral 4) pos (takeSucc _ _ _ xs (i := .one) low out)))

def atBank (s : Program 2) (a r k : Term n) :
    Proof Δ (.eq (entry s (tagTerm 4 a) r k) (tagTerm 4 (act s k r a))) := by
  let xs := args s (tagTerm 4 a) r k
  have t := top (Δ := Δ) s 4 a r k
  have out := actEq (payload (Δ := Δ) s 4 a r k)
  have pos := (binaryComp .sub _ _ xs (numeralEquation xs 8) t).eqTrans
    ((mapTwo .sub (numeralSum 4 4).symmEq (.refl _)).eqTrans (cancelFirst _ _))
  refine (courseEquation (step s) (key (tagTerm 4 a) r) k).eqTrans ?_
  unfold step
  exact binaryComp .nodeCode _ _ xs t (skipLt 3 1 _ t
    (takeSucc _ _ _ xs (i := .numeral 3) pos (takeLt 4 _ t out)))

def atRow (s : Program 2) (x y r k : Term n) :
    Proof Δ (.eq (entry s (joinCode 5 x y) r k) (joinCode 5 x (act s k r y))) := by
  let xs := args s (joinCode 5 x y) r k
  have t := top (Δ := Δ) s 5 (.binary .pairCode x y) r k
  have p := payload (Δ := Δ) s 5 (.binary .pairCode x y) r k
  have l := (unaryComp .leftCode _ xs p).eqTrans (pairFields.left x y)
  have u := actEq ((unaryComp .rightCode _ xs p).eqTrans (pairFields.right x y))
  have out := binaryComp .pairCode _ _ xs l u
  have pos := (binaryComp .sub _ _ xs (numeralEquation xs 8) t).eqTrans
    ((mapTwo .sub (numeralSum 5 3).symmEq (.refl _)).eqTrans (cancelFirst _ _))
  refine (courseEquation (step s) (key (joinCode 5 x y) r) k).eqTrans ?_
  unfold step
  exact binaryComp .nodeCode _ _ xs t (skipLt 3 2 _ t
    (takeSucc _ _ _ xs (i := .numeral 2) pos (skipLt 5 0 _ t (takeLt 5 _ t out))))

def atNumEq (s : Program 2) (a r k : Term n) :
    Proof Δ (.eq (entry s (tagTerm 6 a) r k) (tagTerm 6 a)) := by
  let xs := args s (tagTerm 6 a) r k
  have t := top (Δ := Δ) s 6 a r k
  have out := payload (Δ := Δ) s 6 a r k
  have pos := (binaryComp .sub _ _ xs (numeralEquation xs 8) t).eqTrans
    ((mapTwo .sub (numeralSum 6 2).symmEq (.refl _)).eqTrans (cancelFirst _ _))
  refine (courseEquation (step s) (key (tagTerm 6 a) r) k).eqTrans ?_
  unfold step
  exact binaryComp .nodeCode _ _ xs t (skipLt 3 3 _ t
    (takeSucc _ _ _ xs (i := .one) pos (skipLt 5 1 _ t (skipLt 6 0 _ t out))))

def atLt (s : Program 2) (a r k : Term n) :
    Proof Δ (.eq (entry s (tagTerm 7 a) r k) (tagTerm 7 a)) := by
  let xs := args s (tagTerm 7 a) r k
  have t := top (Δ := Δ) s 7 a r k
  have out := payload (Δ := Δ) s 7 a r k
  refine (courseEquation (step s) (key (tagTerm 7 a) r) k).eqTrans ?_
  unfold step
  exact binaryComp .nodeCode _ _ xs t (skipLt 3 4 _ t
    (takeLt 7 _ t (skipLt 5 2 _ t (skipLt 6 1 _ t out))))

def action (s : Program 2) : Action s 6 where
  run := paramCourse (step s)
  atom := atAtom s
  unary := atNeg s
  both := atJoin s
  bind := atExists s

def atRenderedAtom (s : Program 2) (j : Nat) (lt : j < 2) (x y r k : Term n)
    (room : Room Δ (rendered (joinCode j x y)) r k) :
    Proof Δ (.eq (entry s (rendered (joinCode j x y)) r k)
      (rendered (joinCode j (act s k r x) (act s k r y)))) :=
  (action s).renderAtomEq j lt x y r k room

end TreeScan.Rename.Target
end TimeTravelZF.Aux.Replay.Numeric.Internal
