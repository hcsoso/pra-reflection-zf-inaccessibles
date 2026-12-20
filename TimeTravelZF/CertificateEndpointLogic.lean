import TimeTravelZF.CertificateEndpointAccess

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Assembly
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)} {w g a b c p q d : Term n}
variable {f : Program 2}

def readLeft (j : Nat) (q c : Term n) (h : Proof Δ (checked p w g a)) :
    Proof Δ (reads Base.proofStep Base.left (row w g c j (cons p q)) (seq w g a)) := by
  let s := Base.proofStep
  let z := row w g c j (cons p q)
  have enter := MP.descend (nodeRightGap (Δ := Δ) (seq w g c) (cons (.numeral j) (cons p q)))
    (nodeRightGap (.numeral j) (cons p q))
  exact (ternaryComp .readTable _ _ _ (atRow s z) (root s z) (tableAt s z)
    (MP.left (dataAt s w g c j (cons p q)))).eqTrans
      ((TreeScan.readBelow s (MP.descend enter (nodeGap p q))).eqTrans h)

def readRemote {v t : Term n} (w g : Term n) (j : Nat) (p c : Term n) (h : Proof Δ (checked q v t b)) :
    Proof Δ (reads Base.proofStep Base.right (row w g c j (cons p q)) (seq v t b)) := by
  let s := Base.proofStep
  let z := row w g c j (cons p q)
  have enter := MP.descend (nodeRightGap (Δ := Δ) (seq w g c) (cons (.numeral j) (cons p q)))
    (nodeRightGap (.numeral j) (cons p q))
  exact (ternaryComp .readTable _ _ _ (atRow s z) (root s z) (tableAt s z)
    (MP.right (dataAt s w g c j (cons p q)))).eqTrans
      ((TreeScan.readBelow s (MP.descend enter (nodeRightGap p q))).eqTrans h)

def readRight (j : Nat) (p c : Term n) (h : Proof Δ (checked q w g b)) :=
  readRemote w g j p c h

def lineAt {j : Nat} (h : Proof Δ (reads Base.proofStep f (row w g c j d) a)) :
    Proof Δ (reads Base.proofStep (Base.here f) (row w g c j d) (seq w g a)) :=
  pairAt (widthAt _ _ _ _ _ _) (pairAt (ctxAt _ _ _ _ _ _) h)

def applyRow (ctx : Proof Δ (envOk w g)) (ok : Proof Δ (well w b))
    (l : Proof Δ (checked p w g (arrow a b))) (r : Proof Δ (checked q w g a)) :
    Proof Δ (checked (row w g b 2 (cons p q)) w g b) := by
  have u := readLeft 2 q b l
  have v := readRight 2 p b r
  have e := (ternaryComp MP.combine _ _ _ _ (MP.right (MP.right v)) u v).eqTrans
    (MP.combineEq w g a b)
  exact install (j := 2) (by decide) ctx ok (expectEq e (headerAt _ _ _ _ _ _))

def pairRow (ctx : Proof Δ (envOk w g)) (oa : Proof Δ (well w a)) (ob : Proof Δ (well w b))
    (l : Proof Δ (checked p w g a)) (r : Proof Δ (checked q w g b)) :
    Proof Δ (checked (row w g (conj a b) 11 (cons p q)) w g (conj a b)) := by
  have e := goalAt (Δ := Δ) Base.proofStep w g (conj a b) 11 (cons p q)
  have u := lineAt (MP.left (MP.right e))
  have v := lineAt (MP.right (MP.right e))
  exact install (j := 11) (by decide) ctx (andOk oa ob)
    (bothEq (expectEq (MP.left e) (constantAt 2 _))
      (bothEq (expectEq (readLeft 11 q _ l) u) (expectEq (readRight 11 p _ r) v)))

def leftRow (ctx : Proof Δ (envOk w g)) (oa : Proof Δ (well w a))
    (h : Proof Δ (checked p w g (conj a b))) :
    Proof Δ (checked (row w g a 3 p) w g a) := by
  have e := (singleRead (Δ := Δ) 3 w g a p).eqTrans h
  have t := MP.right (MP.right (MP.right (MP.right e)))
  exact install (j := 3) (by decide) ctx oa
    (expectEq e (lineAt (wrapAt 2 (pairAt (goalAt _ _ _ _ _ _) t))))

def rightRow (ctx : Proof Δ (envOk w g)) (ob : Proof Δ (well w b))
    (h : Proof Δ (checked p w g (conj a b))) :
    Proof Δ (checked (row w g b 4 p) w g b) := by
  have e := (singleRead (Δ := Δ) 4 w g b p).eqTrans h
  have t := MP.left (MP.right (MP.right (MP.right e)))
  exact install (j := 4) (by decide) ctx ob
    (expectEq e (lineAt (wrapAt 2 (pairAt t (goalAt _ _ _ _ _ _)))))

end TimeTravelZF.Arithmetic.Certificate.Assembly
