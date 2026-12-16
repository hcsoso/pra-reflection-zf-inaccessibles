import TimeTravelZF.FoldProof

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

open Arithmetic.Program.Batch

def nilFold (f : Program 3) (x : Term n) :
    Proof Δ (.eq (.binary (Lists.fold (.zero 1) f) x .zero)
      (.unary ((Lists.fold (.zero 1) f).apply₂ (.proj 0) (.zero 1)) x)) := by
  let xs : Fin 1 → Term n := Fin.cases x Fin.elim0
  exact (binaryComp (Lists.fold (.zero 1) f) (.proj 0) (.zero 1) xs
    (.equation (.proj 0 xs)) (.equation (.zero xs))).symmEq

def emptyFold (f : Program 3) :
    Proof Δ (.eq (.unary ((Lists.fold (.zero 1) f).apply₂ (.proj 0) (.zero 1)) .zero) .zero) := by
  let xs : Fin 1 → Term n := Fin.cases .zero Fin.elim0
  exact (nilFold f _).symmEq.eqTrans ((foldNil (.zero 1) f _).eqTrans (.equation (.zero xs)))

def sizeNil : Proof Δ (.eq (.unary Lists.size .zero) .zero) :=
  emptyFold (succ.apply₁ (.proj 1))

def historyNil : Proof Δ (.eq (.unary historyOf .zero) .zero) :=
  emptyFold (nodeCode.apply₂ (.proj 1) (.proj 0))

def sizeCons (m t : Term n) : Proof Δ (.eq (.unary Lists.size (.binary .nodeCode m t))
    (.unary .succ (.unary Lists.size t))) := by
  let f := succ.apply₁ (.proj 1 : Program 3)
  let v := Term.binary (Lists.fold (.zero 1) f) t (.zero : Term n)
  let xs : Fin 3 → Term n := Fin.cases m (Fin.cases v (Fin.cases .zero Fin.elim0))
  exact (nilFold f _).symmEq.eqTrans ((foldCons _ _ _ _ _).eqTrans
    (unaryComp .succ (.proj 1) xs (Proof.eqTrans (.equation (.proj 1 xs)) (nilFold f t))))

def historyCons (m t : Term n) : Proof Δ (.eq (.unary historyOf (.binary .nodeCode m t))
    (.binary .nodeCode (.unary historyOf t) m)) := by
  let f := nodeCode.apply₂ (.proj 1 : Program 3) (.proj 0)
  let v := Term.binary (Lists.fold (.zero 1) f) t (.zero : Term n)
  let xs : Fin 3 → Term n := Fin.cases m (Fin.cases v (Fin.cases .zero Fin.elim0))
  exact (nilFold f _).symmEq.eqTrans ((foldCons _ _ _ _ _).eqTrans
    (binaryComp .nodeCode (.proj 1) (.proj 0) xs
      (Proof.eqTrans (.equation (.proj 1 xs)) (nilFold f t)) (.equation (.proj 0 xs))))

def extendEq (t b : Term n) : Proof Δ (.eq (.binary Batch.extend t b)
    (.binary Lists.append b t)) := by
  let xs : Fin 2 → Term n := Fin.cases t (Fin.cases b Fin.elim0)
  exact binaryComp _ (.proj 1) (.proj 0) xs (.equation (.proj 1 xs)) (.equation (.proj 0 xs))

def extendNil (t : Term n) : Proof Δ (.eq (.binary Batch.extend t .zero) t) := by
  let xs : Fin 1 → Term n := Fin.cases t Fin.elim0
  exact (extendEq t _).eqTrans ((foldNil (.proj 0)
    (nodeCode.apply₂ (.proj 0) (.proj 1)) t).eqTrans (.equation (.proj 0 xs)))

def extendCons (t m b : Term n) :
    Proof Δ (.eq (.binary Batch.extend t (.binary .nodeCode m b))
      (.binary .nodeCode m (.binary Batch.extend t b))) := by
  let f := nodeCode.apply₂ (.proj 0 : Program 3) (.proj 1)
  let xs : Fin 3 → Term n := Fin.cases m (Fin.cases (.binary Lists.append b t) (Fin.cases t Fin.elim0))
  exact (extendEq t _).eqTrans ((foldCons (.proj 0) f m b t).eqTrans
    (binaryComp .nodeCode (.proj 0) (.proj 1) xs (.equation (.proj 0 xs))
      (Proof.eqTrans (.equation (.proj 1 xs)) (extendEq t b).symmEq)))

def runOpen (N s b : Term n) :
    Proof Δ (.eq (.ternary runBlock N s b)
      (.binary (Lists.fold rightCode Batch.combine) b (.binary .pairCode N s))) := by
  let xs : Fin 3 → Term n := Fin.cases N (Fin.cases s (Fin.cases b Fin.elim0))
  exact binaryComp _ (.proj 2) _ xs (.equation (.proj 2 xs))
    (binaryComp .pairCode (.proj 0) (.proj 1) xs (.equation (.proj 0 xs)) (.equation (.proj 1 xs)))

def runNil (N s : Term n) : Proof Δ (.eq (.ternary runBlock N s .zero) s) :=
  (runOpen N s _).eqTrans ((foldNil _ _ _).eqTrans (pairFields.right N s))

def tick := Program.Replay.advance boardMoves.d boardMoves.t
def replayP := Program.Replay.replay seedCode boardMoves.d boardMoves.t

def runCons (N s m b : Term n) :
    Proof Δ (.eq (.ternary runBlock N s (.binary .nodeCode m b))
      (.ternary tick N (.ternary runBlock N s b) m)) := by
  let p := Term.binary .pairCode N s
  let v := Term.binary (Lists.fold rightCode Batch.combine) b p
  let xs : Fin 3 → Term n := Fin.cases m (Fin.cases v (Fin.cases p Fin.elim0))
  have left := (unaryComp .leftCode (.proj 2) xs (.equation (.proj 2 xs)) (Δ := Δ)).eqTrans
    (pairFields.left N s)
  exact (runOpen N s _).eqTrans ((foldCons _ _ _ _ _).eqTrans
    (ternaryComp tick _ (.proj 1) (.proj 0) xs left
      (Proof.eqTrans (.equation (.proj 1 xs)) (runOpen N s b).symmEq) (.equation (.proj 0 xs))))

def replayCons (N m t : Term n) :
    Proof Δ (.eq (.binary replayP (.unary historyOf (.binary .nodeCode m t)) N)
      (.ternary tick N (.binary replayP (.unary historyOf t) N) m)) :=
  (mapTwo replayP (historyCons m t) (.refl N)).eqTrans (replayNext _ _ _ _ _ _)

end TimeTravelZF.Aux.Replay.Numeric.Internal
