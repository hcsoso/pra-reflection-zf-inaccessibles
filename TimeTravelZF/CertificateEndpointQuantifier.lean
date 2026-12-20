import TimeTravelZF.CertificateEndpointLogic

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Assembly
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)} {w g a b t p q d : Term n}

def outerCtx (g : Term n) := Term.unary Shift.liftContext g
def raisedGoal (b : Term n) := Term.binary Shift.form b .zero
def instanceOf (a t : Term n) := Term.binary Substitution.instantiate a t

def freshAt (w g b : Term n) (j : Nat) (d : Term n) :
    Proof Δ (reads Base.proofStep Base.fresh (row w g b j d) (.unary .succ w)) :=
  unaryComp .succ _ _ (widthAt _ _ _ _ _ _)

def outerAt (w g b : Term n) (j : Nat) (d : Term n) :
    Proof Δ (reads Base.proofStep Base.outer (row w g b j d) (outerCtx g)) :=
  unaryComp Shift.liftContext _ _ (ctxAt _ _ _ _ _ _)

def everyRow (ctx : Proof Δ (envOk w g)) (ok : Proof Δ (well (.unary .succ w) a))
    (child : Proof Δ (checked p (.unary .succ w) (outerCtx g) a)) :
    Proof Δ (checked (row w g (bind a) 5 p) w g (bind a)) := by
  have e := goalAt (Δ := Δ) Base.proofStep w g (bind a) 5 p
  have u := (singleRead (Δ := Δ) 5 w g (bind a) p).eqTrans child
  exact install (j := 5) (by decide) ctx (allOk ok)
    (bothEq (expectEq (MP.left e) (constantAt 4 _))
      (expectEq u (pairAt (freshAt _ _ _ _ _) (pairAt (outerAt _ _ _ _ _) (MP.right e)))))

def casesRow (ctx : Proof Δ (envOk w g)) (ok : Proof Δ (well w b))
    (major : Proof Δ (checked p w g (cons (.numeral 5) a)))
    (minor : Proof Δ (checked q (.unary .succ w) (cons a (outerCtx g)) (raisedGoal b))) :
    Proof Δ (checked (row w g b 7 (cons p q)) w g b) := by
  let s := Base.proofStep
  let xs := atRow s (row w g b 7 (cons p q))
  have l := readLeft 7 q b major
  have r := readRemote w g 7 p b minor
  have body := MP.right (MP.right (MP.right l))
  have shift := binaryComp Shift.form _ (.zero 2) xs (goalAt (Δ := Δ) s w g b 7 (cons p q))
    (.equation (.zero xs))
  have env := pairAt body (outerAt _ _ _ _ _)
  exact install (j := 7) (by decide) ctx ok
    (bothEq (expectEq l (lineAt (wrapAt 5 body)))
      (expectEq r (pairAt (freshAt _ _ _ _ _) (pairAt env shift))))

def witnessAt (g b : Term n) (j : Nat) (p : Term n) (ok : Proof Δ (expression w t)) :
    Proof Δ (reads Base.proofStep Base.witnessTest (row w g b j (cons t p)) .one) := by
  have h := MP.left (dataAt (Δ := Δ) Base.proofStep w g b j (cons t p))
  exact expectEq ((binaryComp Expression.valid _ _ _ h (widthAt _ _ _ _ _ _)).eqTrans ok)
    (constantAt 1 _)

def packRow (ctx : Proof Δ (envOk w g)) (ok : Proof Δ (well (.unary .succ w) a))
    (arg : Proof Δ (expression w t)) (child : Proof Δ (checked p w g (instanceOf a t))) :
    Proof Δ (checked (row w g (cons (.numeral 5) a) 12 (cons t p)) w g (cons (.numeral 5) a)) := by
  let b := cons (.numeral 5) a
  have e := goalAt (Δ := Δ) Base.proofStep w g b 12 (cons t p)
  have h := MP.left (dataAt (Δ := Δ) Base.proofStep w g b 12 (cons t p))
  have inst := binaryComp Substitution.instantiate _ _ _ (MP.right e) h
  exact install (j := 12) (by decide) ctx (exOk ok)
    (bothEq (witnessAt _ _ _ _ arg) (bothEq (expectEq (MP.left e) (constantAt 5 _))
      (expectEq (readRight 12 t b child) (lineAt inst))))

def specializeRow (ctx : Proof Δ (envOk w g)) (ok : Proof Δ (well w (instanceOf a t)))
    (arg : Proof Δ (expression w t)) (child : Proof Δ (checked p w g (bind a))) :
    Proof Δ (checked (row w g (instanceOf a t) 6 (cons t p)) w g (instanceOf a t)) := by
  let b := instanceOf a t
  have e := readRight 6 t b child
  have h := MP.left (dataAt (Δ := Δ) Base.proofStep w g b 6 (cons t p))
  have body := MP.right (MP.right (MP.right e))
  have inst := binaryComp Substitution.instantiate _ _ _ body h
  exact install (j := 6) (by decide) ctx ok
    (bothEq (witnessAt _ _ _ _ arg) (bothEq (expectEq e (lineAt (wrapAt 4 body)))
      (expectEq (goalAt _ _ _ _ _ _) inst)))

end TimeTravelZF.Arithmetic.Certificate.Assembly
