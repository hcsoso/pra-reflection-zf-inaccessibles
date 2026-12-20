import TimeTravelZF.CertificateEndpointQuantifier

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Assembly
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)} {w g a b x y t p q d : Term n}
variable {u v s : Program 2}

def successorCode (x : Term n) := appCode .one (.numeral (program .succ)) (cons x .zero)
def zeroCode : Term n := .numeral Base.Equations.literal

def eqRead (l : Proof Δ (reads s u p x)) (r : Proof Δ (reads s v p y)) :
    Proof Δ (reads s (Base.binary 1 u v) p (equals x y)) :=
  wrapAt 1 (pairAt l r)

def succRead (h : Proof Δ (reads s u p x)) :
    Proof Δ (reads s (Base.successor u) p (successorCode x)) :=
  wrapAt 1 (wrapAt 1 (wrapAt (program .succ) (pairAt h (.equation (.zero (atRow s p))))))

def leafRow {j : Nat} (lt : j < 18) (e : Base.tests j = Base.leafTest u)
    (ctx : Proof Δ (envOk w g)) (ok : Proof Δ (well w a))
    (h : Proof Δ (reads Base.proofStep u (row w g a j .zero) a)) :
    Proof Δ (checked (row w g a j .zero) w g a) := by
  apply install lt ctx ok
  rw [e]
  have z : Proof Δ (reads Base.proofStep (.zero 2) (row w g a j .zero) .zero) :=
    .equation (.zero (atRow _ _))
  exact bothEq (expectEq (dataAt _ _ _ _ _ _) z) (expectEq (goalAt _ _ _ _ _ _) h)

def reflRow (ctx : Proof Δ (envOk w g)) (ok : Proof Δ (expression w x)) :
    Proof Δ (checked (row w g (equals x x) 13 .zero) w g (equals x x)) := by
  have e := MP.left (MP.right (goalAt (Δ := Δ) Base.proofStep w g (equals x x) 13 .zero))
  exact leafRow (by decide) rfl ctx (equalsOk ok ok) (eqRead e e)

def apart (x : Term n) := neg (equals (successorCode x) zeroCode)

def apartRow (ctx : Proof Δ (envOk w g)) (ok : Proof Δ (expression w x)) :
    Proof Δ (checked (row w g (apart x) 15 .zero) w g (apart x)) := by
  let s := Base.proofStep
  let xs := atRow s (row w g (apart x) 15 .zero)
  have e := firstEq (goalAt (Δ := Δ) s w g (apart x) 15 .zero)
  have a := MP.left (MP.right e)
  have t := MP.left (MP.right (MP.right (MP.right a)))
  have eq := eqRead (succRead t) (constantAt Base.Equations.literal xs)
  have z := (constantAt (Coding.node 0 0) xs (Δ := Δ)).eqTrans (nodeNumeral 0 0)
  exact leafRow (by decide) rfl ctx (negOk (equalsOk (appOne .succ ok) (literalOk w)))
    (arrowEq eq z)

def injection (x y : Term n) :=
  arrow (equals (successorCode x) (successorCode y)) (equals x y)

def injectionRow (ctx : Proof Δ (envOk w g)) (hx : Proof Δ (expression w x))
    (hy : Proof Δ (expression w y)) :
    Proof Δ (checked (row w g (injection x y) 16 .zero) w g (injection x y)) := by
  have e := secondEq (goalAt (Δ := Δ) Base.proofStep w g (injection x y) 16 .zero)
  have l := MP.left (MP.right e)
  have r := MP.right (MP.right e)
  exact leafRow (by decide) rfl ctx
    (arrowOk (equalsOk (appOne .succ hx) (appOne .succ hy)) (equalsOk hx hy))
    (arrowEq (eqRead (succRead l) (succRead r)) (eqRead l r))

def equationRow (ctx : Proof Δ (envOk w g)) (hx : Proof Δ (expression w x))
    (hy : Proof Δ (expression w y))
    (eq : Proof Δ (.eq (.binary Base.Equations.result x d) y)) :
    Proof Δ (checked (row w g (equals x y) 8 d) w g (equals x y)) := by
  have e := goalAt (Δ := Δ) Base.proofStep w g (equals x y) 8 d
  have r := (binaryComp Base.Equations.result _ _ _ (MP.left (MP.right e))
    (dataAt _ _ _ _ _ _)).eqTrans eq
  exact install (j := 8) (by decide) ctx (equalsOk hx hy)
    (bothEq (expectEq (MP.left e) (constantAt 1 _)) (expectEq r (MP.right (MP.right e))))

end TimeTravelZF.Arithmetic.Certificate.Assembly
