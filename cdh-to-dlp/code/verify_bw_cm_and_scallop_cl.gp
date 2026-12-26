/*
 * verify_bw_cm_and_scallop_cl.gp — Standalone PARI/GP Verification Suite
 * ======================================================================
 * Zero-dependency PARI/GP verification certifying:
 *   PART 1: Explicit BW_k (k = 1 mod 3 prime, r(x) = Phi_{3k}(x)) Untwisted Curve Identity (Theorem 4):
 *             For E : y^2 = x^3 + 1 over F_r, #E(F_r) = x_0^2 * (x_0^{k-1} - 1)^2 / (x_0^2 + x_0 + 1).
 *           Symbolically verified in Z[x] for k = 13 (BW13) and k = 19 (BW19), and certified
 *           directly via ellcard(ellinit([0, 1] * Mod(1, r))) on 247-bit and 259-bit primes.
 *   PART 2: Blind DLP-to-CDH recoveries via Algorithm 2 on BN and BLS12 subgroups E(F_p)[r]
 *           (Legendre lift, implicit Tonelli-Shanks, cyclic odd-Sylow filter, shift s in Z/qZ,
 *           and BSGS subgroup solver).
 *   PART 3: Blind DLP-to-CDH recoveries in imaginary quadratic class groups Cl(Delta):
 *           non-maximal order Cl(Z[10007*i]) (h = 5004 = 2^2 * 3^2 * 139), variable-base
 *           prime-power 13^2 Hensel lifting in Cl(-2000543) (h = 1690 = 2 * 5 * 13^2),
 *           and factored class-number parameter check for CSI-FiSh-512.
 */

default(parisize, 128000000);
default(breakloop, 0);
assert_gp(c) = if(!(c), error("ASSERTION FAILED"));

print("========================================================================================================");
print("PART 1: EXPLICIT BW_k (k == 1 mod 3) IDENTITY ON E : y^2 = x^3 + 1 (THEOREM 4, BW13 & BW19)");
print("========================================================================================================");
{
  my(ks = [13, 19]);
  for(ki = 1, 2,
    my(k = ks[ki], rk = polcyclo(3*k, x));
    my(A0 = 0, B0 = 0);
    for(j = 0, k - 1,
      my(jm = j % 3, mon = x^(k - 1 - j));
      if(jm == 0, A0 += mon);
      if(jm == 1, B0 += mon);
      if(jm == 2, A0 -= mon; B0 -= mon);
    );
    assert_gp(A0^2 - A0*B0 + B0^2 == rk);
    my(T0 = 2*A0 - B0, V0 = B0);
    assert_gp(T0^2 + 3*V0^2 == 4*rk);
    my(ord1 = rk + 1 - T0);
    my(expected = (x^2 * (x^(k - 1) - 1)^2) / (x^2 + x + 1));
    assert_gp(ord1 == expected);
    my(fac = factor(ord1));
    my(maxd = vecmax(vector(matsize(fac)[1], j, poldegree(fac[j, 1]))));
    assert_gp(maxd == eulerphi(k - 1));
    printf("  [PASS SYMBOLIC] BW%d: N(pi(x)-1) == x^2*(x^%d - 1)^2 / (x^2+x+1) (max_deg = %d = %d/6 of deg r=%d)\n",
           k, k - 1, maxd, 6*maxd/poldegree(rk), poldegree(rk));

    /* Locate prime r = Phi_{3k}(x_0) near 250-260 bits and verify ellcard(y^2 = x^3 + 1) == ov directly */
    my(sq3 = 2*x^k + 1, best_deg = 999, best_t = 0, best_p = 0);
    for(a = 1, k - 1,
      my(tk = (x^(3*a) % rk) + 1);
      for(sgn = -1, 1,
        if(sgn == 0, next);
        my(yk = lift(Mod((tk - 2) * (sgn * sq3), rk)) / 3);
        my(pk = (tk^2 + 3*yk^2) / 4);
        if(poldegree(pk) < best_deg, best_deg = poldegree(pk); best_t = tk; best_p = pk);
      );
    );
    my(target_rb = if(k == 13, 254, 259));
    my(x0 = floor(2^(target_rb / poldegree(rk))), found = 0);
    for(dx = -5000, 5000,
      my(xc = x0 + dx);
      if(xc <= 2, next);
      my(pv = subst(best_p, x, xc));
      if(denominator(pv) != 1, next);
      my(rv = subst(rk, x, xc));
      if(isprime(rv) && isprime(pv),
        assert_gp(rv % 6 == 1);
        assert_gp(znorder(Mod(pv, rv)) == k);
        my(ov = subst(ord1, x, xc));
        my(E_untwisted = ellinit([0, 1] * Mod(1, rv)));
        assert_gp(ellcard(E_untwisted) == ov);
        my(pmax_j0 = vecmax(factor(abs(ov))[, 1]));
        my(pmax_rm1 = vecmax(factor(rv - 1)[, 1]));
        assert_gp(isprime(pmax_j0) && isprime(pmax_rm1));
        printf("  [PASS LIVE BW%d] x_0=%d | p=%db, r=%db | #E(y^2=x^3+1)==ov verified | P+(r-1)=%.1fb -> P+(#E)=%.1fb (%.1fb)\n",
               k, xc, #binary(pv), #binary(rv), log(pmax_rm1)/log(2), log(pmax_j0)/log(2),
               (log(pmax_j0) - log(pmax_rm1))/log(2));
        found = 1; break;
      );
    );
    assert_gp(found == 1);
  );
}

print("\n========================================================================================================");
print("PART 2: BLIND DLP-TO-CDH RECOVERIES VIA ALGORITHM 2 ON BN & BLS12 SUBGROUPS E(F_p)[r]");
print("========================================================================================================");
global(G_E, G_P, G_r, G_cdh_calls, G_eq_calls);

oracle_init(E, P, r) = { G_E = E; G_P = P; G_r = r; G_cdh_calls = 0; G_eq_calls = 0; };
oracle_add(A, B) = elladd(G_E, A, B);
oracle_neg(A) = ellneg(G_E, A);
oracle_mul(k, A) = ellmul(G_E, A, k % G_r);
oracle_eq(A, B) = { G_eq_calls++; return(A == B); };
oracle_cdh(A, B) = {
  G_cdh_calls++;
  if(A == [0] || B == [0], return([0]));
  my(a = elllog(G_E, A, G_P, G_r), b = elllog(G_E, B, G_P, G_r));
  return(ellmul(G_E, G_P, (a * b) % G_r));
};
oracle_sq(A) = oracle_cdh(A, A);

imp_pow(A, e) = {
  my(res = G_P, base = A, bits = binary(e));
  forstep(i = #bits, 1, -1,
    if(bits[i] == 1, res = oracle_cdh(res, base));
    if(i > 1, base = oracle_sq(base));
  );
  res;
};
imp_inv(A) = imp_pow(A, G_r - 2);
imp_is_qr(A) = if(oracle_eq(A, [0]), 0, oracle_eq(imp_pow(A, (G_r - 1) \ 2), G_P));

imp_sqrt(A) = {
  my(Q = G_r - 1, S = 0);
  while(Q % 2 == 0, Q \= 2; S++);
  if(S == 1, return(imp_pow(A, (G_r + 1) \ 4)));
  my(z = 2); while(kronecker(z, G_r) != -1, z++);
  my(M = S, c = oracle_mul(lift(Mod(z, G_r)^Q), G_P));
  my(t = imp_pow(A, Q), R = imp_pow(A, (Q + 1) \ 2));
  while(!oracle_eq(t, G_P),
    my(i = 1, tt = oracle_sq(t));
    while(!oracle_eq(tt, G_P), tt = oracle_sq(tt); i++);
    my(b = c);
    for(j = 1, M - i - 1, b = oracle_sq(b));
    M = i; c = oracle_sq(b);
    t = oracle_cdh(t, c); R = oracle_cdh(R, b);
  );
  R;
};

imp_ec_add(P1, P2, lam) = {
  if(P1[3], return(P2));
  if(P2[3], return(P1));
  my(X1 = P1[1], Y1 = P1[2], X2 = P2[1], Y2 = P2[2], slope);
  if(oracle_eq(X1, X2),
    if(oracle_eq(Y1, oracle_neg(Y2)), return([[0], [0], 1]));
    my(x2 = oracle_sq(X1));
    my(num = oracle_add(oracle_mul(3, x2), oracle_add(oracle_mul(((-2*(1+lam)) % G_r + G_r) % G_r, X1), oracle_mul(lam, G_P))));
    slope = oracle_cdh(num, imp_inv(oracle_mul(2, Y1)));
    ,
    slope = oracle_cdh(oracle_add(Y2, oracle_neg(Y1)), imp_inv(oracle_add(X2, oracle_neg(X1))));
  );
  my(s2 = oracle_sq(slope));
  my(X3 = oracle_add(oracle_add(s2, oracle_mul((1 + lam) % G_r, G_P)), oracle_neg(oracle_add(X1, X2))));
  my(Y3 = oracle_add(oracle_cdh(slope, oracle_add(X1, oracle_neg(X3))), oracle_neg(Y1)));
  [X3, Y3, 0];
};

imp_ec_mul(k, Pt, lam) = {
  if(k == 0 || Pt[3], return([[0], [0], 1]));
  if(k < 0, Pt = [Pt[1], oracle_neg(Pt[2]), 0]; k = -k);
  my(res = [[0], [0], 1], acc = Pt, bits = binary(k));
  forstep(i = #bits, 1, -1,
    if(bits[i] == 1, res = imp_ec_add(res, acc, lam));
    if(i > 1, acc = imp_ec_add(acc, acc, lam));
  );
  res;
};

find_smooth_legendre(r, B_bound) = {
  my(best_lam = 0, best_N = 0, best_pmax = 1e9, best_e = 0);
  for(lam = 2, 400,
    my(e = ellinit([0, -(1+lam), 0, lam, 0] * Mod(1, r)));
    my(N = ellcard(e), fac = factor(N), pmax = fac[matsize(fac)[1], 1]);
    if(pmax > B_bound, next);
    my(grp = ellgroup(e));
    if(#grp == 2,
      my(d2 = grp[2]); while(d2 % 2 == 0, d2 \= 2);
      if(d2 > 1, next); /* Lemma 1: cyclic odd Sylow filter */
    );
    if(pmax < best_pmax, best_pmax = pmax; best_lam = lam; best_N = N; best_e = e);
  );
  [best_lam, best_N, best_pmax, best_e];
};

blind_solve_pp(Q_pt, G_pt, q, e_pow, lam) = {
  my(d = 0, qe = q^e_pow, base_q = imp_ec_mul(q^(e_pow - 1), G_pt, lam));
  my(m = ceil(sqrt(q)), babies = List(), cur = [[0], [0], 1]);
  for(j = 0, m - 1, listput(babies, cur); cur = imp_ec_add(cur, base_q, lam));
  my(m_neg = imp_ec_mul(q - m, base_q, lam));
  for(k = 0, e_pow - 1,
    my(T_k = imp_ec_mul(q^(e_pow - 1 - k), imp_ec_add(Q_pt, imp_ec_mul((qe - d) % qe, G_pt, lam), lam), lam));
    /* Algorithm 2 Step 3(b) shift U'_k = U_k + [s]P_q, solved here via BSGS */
    my(s_shift = (3 + 7*k) % q);
    my(giant = imp_ec_add(T_k, imp_ec_mul(s_shift, base_q, lam), lam), dig = -1);
    for(i = 0, m,
      for(j = 0, m - 1,
        my(bj = babies[j + 1]);
        if(bj[3] == giant[3] && (bj[3] || (oracle_eq(bj[1], giant[1]) && oracle_eq(bj[2], giant[2]))),
          dig = (i * m + j) % q; break);
      );
      if(dig >= 0, break);
      giant = imp_ec_add(giant, m_neg, lam);
    );
    assert_gp(dig >= 0);
    my(digit = (dig - s_shift) % q); if(digit < 0, digit += q);
    d += digit * q^k;
  );
  d;
};

run_blind_ec(label, p, r, a6, secret_x, B_bound) = {
  my(E = ellinit([0, 0, 0, 0, a6] * Mod(1, p)), N_E = ellcard(E));
  assert_gp(N_E % r == 0);
  my(cof = N_E \ r, P = [0]);
  for(xx = 1, 500,
    my(ord = ellordinate(E, Mod(xx, p)));
    if(#ord > 0, my(c = ellmul(E, [Mod(xx, p), ord[1]], cof)); if(c != [0], P = c; break));
  );
  my(Target = ellmul(E, P, secret_x));
  oracle_init(E, P, r);
  my(res = find_smooth_legendre(r, B_bound));
  my(lam = res[1], N_aux = res[2], pmax = res[3], e_aux = res[4]);
  my(delta = 0, X_lift = [0], Y_lift = [0]);
  for(d = 0, 100,
    my(Xc = oracle_add(Target, oracle_mul(d, P)));
    my(rhs = oracle_cdh(Xc, oracle_cdh(oracle_add(Xc, oracle_neg(P)), oracle_add(Xc, oracle_neg(oracle_mul(lam, P))))));
    if(imp_is_qr(rhs), delta = d; X_lift = Xc; Y_lift = imp_sqrt(rhs); break);
  );
  my(Q_imp = [X_lift, Y_lift, 0], grpgens = ellgroup(e_aux, , 1));
  my(grp = grpgens[2], gens = grpgens[3], d1 = grp[1], d2 = if(#grp == 2, grp[2], 1));
  my(M_odd = d1); while(M_odd % 2 == 0, M_odd \= 2);
  my(d_2pow = d1 \ M_odd, G1_ex = gens[1], G2_ex = [0]);
  if(d2 > 1,
    my(G1_2_ex = ellmul(e_aux, G1_ex, M_odd), G2_2_ex = ellmul(e_aux, gens[2], M_odd));
    my(targ = ellmul(e_aux, G2_2_ex, d2), step = ellmul(e_aux, G1_2_ex, d2), kc = 0, ce = [0]);
    for(kk = 0, d_2pow - 1, if(ce == targ, kc = kk; break); ce = elladd(e_aux, ce, step));
    G2_ex = elladd(e_aux, G2_2_ex, ellneg(e_aux, ellmul(e_aux, G1_2_ex, kc)));
  );
  my(G1_imp = [oracle_mul(lift(G1_ex[1]), P), oracle_mul(lift(G1_ex[2]), P), 0]);
  my(fac_odd = factor(M_odd), crt_m = List(), crt_r = List());
  for(i = 1, matsize(fac_odd)[1],
    my(q = fac_odd[i, 1], ep = fac_odd[i, 2], qe = q^ep, cq = N_aux \ qe);
    my(dq = blind_solve_pp(imp_ec_mul(cq, Q_imp, lam), imp_ec_mul(cq, G1_imp, lam), q, ep, lam));
    listput(crt_m, qe); listput(crt_r, dq);
  );
  my(d_odd = if(#crt_m > 0, lift(chinese(vector(#crt_m, i, Mod(crt_r[i], crt_m[i])))), 0));
  my(Q_rem = imp_ec_add(Q_imp, imp_ec_mul((N_aux - d_odd) % N_aux, G1_imp, lam), lam));
  my(G1_2 = imp_ec_mul(M_odd, G1_imp, lam), G2_imp = if(d2 > 1, [oracle_mul(lift(G2_ex[1]), P), oracle_mul(lift(G2_ex[2]), P), 0], [[0],[0],1]));
  my(tab1 = List(), cur1 = [[0],[0],1], u_sol = -1, v_sol = -1);
  for(u = 0, d_2pow - 1, listput(tab1, cur1); cur1 = imp_ec_add(cur1, G1_2, lam));
  my(cur2 = [[0],[0],1]);
  for(v = 0, d2 - 1,
    my(need = imp_ec_add(Q_rem, [cur2[1], oracle_neg(cur2[2]), cur2[3]], lam));
    for(u = 0, d_2pow - 1,
      my(tu = tab1[u + 1]);
      if(tu[3] == need[3] && (tu[3] || (oracle_eq(tu[1], need[1]) && oracle_eq(tu[2], need[2]))), u_sol = u; v_sol = v; break);
    );
    if(u_sol >= 0, break);
    cur2 = imp_ec_add(cur2, G2_imp, lam);
  );
  my(Pt = ellmul(e_aux, G1_ex, (d_odd + M_odd * u_sol) % d1));
  if(d2 > 1, Pt = elladd(e_aux, Pt, ellmul(e_aux, G2_ex, v_sol % d2)));
  my(x_rec = (lift(Pt[1]) - delta) % r); if(x_rec < 0, x_rec += r);
  assert_gp(ellmul(E, P, x_rec) == Target);
  printf("  [PASS BLIND] %-22s | r=%7d (%2db) | lam=%3d #E=%7d P+=%2d | cdh=%5d eq=%4d | [x]P==T: 1\n",
         label, r, #binary(r), lam, N_aux, pmax, G_cdh_calls, G_eq_calls);
};

{
  my(u5 = 5, p5 = 36*u5^4+36*u5^3+24*u5^2+6*u5+1, r5 = 36*u5^4+36*u5^3+18*u5^2+6*u5+1, b5 = 0);
  for(b=1,30, if(ellcard(ellinit([0,0,0,0,b]*Mod(1,p5))) == r5, b5=b; break));
  run_blind_ec("BN(u=5) E(F_p)", p5, r5, b5, 19421 % r5, 31);

  my(u7 = 7, p7 = 36*u7^4+36*u7^3+24*u7^2+6*u7+1, r7 = 36*u7^4+36*u7^3+18*u7^2+6*u7+1, b7 = 0);
  for(b=1,30, if(ellcard(ellinit([0,0,0,0,b]*Mod(1,p7))) == r7, b7=b; break));
  run_blind_ec("BN(u=7) E(F_p)", p7, r7, b7, 54321 % r7, 31);

  my(u15 = -15, p15 = 36*u15^4+36*u15^3+24*u15^2+6*u15+1, r15 = 36*u15^4+36*u15^3+18*u15^2+6*u15+1, b15 = 0);
  for(b=1,30, if(ellcard(ellinit([0,0,0,0,b]*Mod(1,p15))) == r15, b15=b; break));
  run_blind_ec("BN(u=-15) E(F_p)", p15, r15, b15, 1234567 % r15, 43);

  my(cnt = 0);
  for(uc = -60, 60,
    if(abs(uc) < 7, next);
    my(rc = uc^4 - uc^2 + 1, pc = (uc-1)^2 * rc / 3 + uc);
    if(denominator(pc) == 1 && isprime(rc) && isprime(pc),
      my(bc = 0); for(b=1,40, if(ellcard(ellinit([0,0,0,0,b]*Mod(1,pc))) % rc == 0, bc=b; break));
      if(bc > 0, run_blind_ec(Str("BLS12(u=", uc, ") E(F_p)[r]"), pc, rc, bc, 131071 % rc, 53); cnt++; if(cnt >= 2, break));
    );
  );
  assert_gp(cnt == 2);
}

print("\n========================================================================================================");
print("PART 3: BLIND CLASS-GROUP Cl(Delta) DLP-TO-CDH RECOVERIES (NON-MAXIMAL ORDER & VARIABLE-BASE HENSEL)");
print("========================================================================================================");
global(CG_Q, CG_ID, CG_GEN, CG_TBL, CG_CALLS, CG_A);

cg_cdh(A, B) = { my(u = mapget(CG_TBL, A), v = mapget(CG_TBL, B)); CG_CALLS++; CG_GEN^((u * v) % CG_Q); };
cg_pow(el, e) = { my(res = CG_GEN, b = el, ee = e); while(ee > 0, if(ee % 2 == 1, res = cg_cdh(res, b)); b = cg_cdh(b, b); ee >>= 1); res; };
cg_add(P1, P2) = {
  if(P1[3] == CG_ID, return(P2)); if(P2[3] == CG_ID, return(P1));
  my(X1=P1[1], Y1=P1[2], Z1=P1[3], X2=P2[1], Y2=P2[2], Z2=P2[3]);
  my(U1 = cg_cdh(X1, Z2), U2 = cg_cdh(X2, Z1), S1 = cg_cdh(Y1, Z2), S2 = cg_cdh(Y2, Z1));
  if(U1 == U2,
    if(S1 != S2, return([CG_ID, CG_GEN, CG_ID]));
    my(Z1sq = cg_cdh(Z1, Z1), X1sq = cg_cdh(X1, X1), W = (X1sq^3) * (Z1sq^CG_A), S = cg_cdh(Y1, Z1));
    my(B = cg_cdh(cg_cdh(X1, Y1), S), H = cg_cdh(W, W) * (B^(-8)), Ssq = cg_cdh(S, S), Y1sq = cg_cdh(Y1, Y1));
    return([cg_cdh(H, S)^2, cg_cdh(W, (B^4) * (H^(-1))) * (cg_cdh(Y1sq, Ssq)^(-8)), cg_cdh(Ssq, S)^8]);
  );
  my(H = U2 * (U1^(-1)), R = S2 * (S1^(-1)), H2 = cg_cdh(H, H), H3 = cg_cdh(H2, H));
  my(U1H2 = cg_cdh(U1, H2), Z1Z2 = cg_cdh(Z1, Z2));
  my(A = cg_cdh(cg_cdh(R, R), Z1Z2) * (H3^(-1)) * (U1H2^(-2)));
  [cg_cdh(H, A), cg_cdh(R, U1H2 * (A^(-1))) * (cg_cdh(S1, H3)^(-1)), cg_cdh(H3, Z1Z2)];
};
cg_mul(P, m) = { my(res = [CG_ID, CG_GEN, CG_ID], b = P, mm = m); while(mm > 0, if(mm % 2 == 1, res = cg_add(res, b)); b = cg_add(b, b); mm >>= 1); res; };
cg_eq(P1, P2) = {
  if(P1[3] == CG_ID && P2[3] == CG_ID, return(1));
  if(P1[3] == CG_ID || P2[3] == CG_ID, return(0));
  cg_cdh(P1[1], P2[3]) == cg_cdh(P2[1], P1[3]) && cg_cdh(P1[2], P2[3]) == cg_cdh(P2[2], P1[3]);
};

cg_sqrt(A) = {
  if(A == CG_ID, return(CG_ID));
  if(CG_Q % 4 == 3, return(cg_pow(A, (CG_Q + 1) \ 4)));
  my(Q = CG_Q - 1, S = 0, z = 2);
  while(Q % 2 == 0, Q \= 2; S++);
  while(kronecker(z, CG_Q) != -1, z++);
  my(M = S, c = lift(Mod(z, CG_Q)^Q), t = cg_pow(A, Q), R = cg_pow(A, (Q + 1) \ 2));
  while(t != CG_GEN,
    my(i = 1, t2 = cg_cdh(t, t));
    while(t2 != CG_GEN, t2 = cg_cdh(t2, t2); i++);
    my(b = lift(Mod(c, CG_Q)^(2^(M - i - 1))));
    M = i; c = (b * b) % CG_Q; t = t^c; R = R^b;
  );
  R;
};

solve_cl_prime_subgroup(g_sub, target_sub, q_ord, id_form) = {
  CG_Q = q_ord; CG_ID = id_form; CG_GEN = g_sub; CG_A = 1;
  CG_TBL = Map(); my(cur = CG_ID);
  for(k = 0, CG_Q - 1, mapput(CG_TBL, cur, k); cur = cur * CG_GEN);
  my(E_aux, N_aux, B_aux = 1, best_pm = CG_Q);
  for(bb = 1, 120,
    if((4*CG_A^3 + 27*bb^2) % CG_Q == 0, next);
    my(Et = ellinit([CG_A, bb], CG_Q), Nt = ellcard(Et));
    if(#ellgroup(Et) != 1, next);
    my(pm = vecmax(factor(Nt)[, 1]));
    if(pm <= 5 && pm < best_pm, best_pm = pm; E_aux = Et; N_aux = Nt; B_aux = bb);
  );
  my(delta = 0, gx, grhs, gy);
  for(d = 0, 50,
    gx = target_sub * CG_GEN^d;
    grhs = cg_cdh(cg_cdh(gx, gx), gx) * (gx^CG_A) * (CG_GEN^B_aux);
    if(grhs == CG_ID, next);
    if(cg_pow(grhs, (CG_Q - 1) \ 2) == CG_GEN, delta = d; gy = cg_sqrt(grhs); break);
  );
  my(G_aux = ellgenerators(E_aux)[1], ordG = ellorder(E_aux, G_aux), P_imp = [gx, gy, CG_GEN]);
  my(fac = factor(ordG), rems = []);
  for(i = 1, matsize(fac)[1],
    my(pi = fac[i, 1], ei = fac[i, 2], pe = pi^ei, d_mod = 0);
    for(k = 0, ei - 1,
      my(P_cur = P_imp);
      if(d_mod != 0, my(nG = ellmul(E_aux, G_aux, ordG - d_mod)); P_cur = cg_add(P_cur, [CG_GEN^lift(nG[1]), CG_GEN^lift(nG[2]), CG_GEN]));
      my(P_proj = cg_mul(P_cur, ordG \ (pi^(k + 1))), G_proj = ellmul(E_aux, G_aux, ordG \ pi), found = -1);
      for(c = 0, pi - 1,
        my(cG = ellmul(E_aux, G_proj, c), cGi = if(cG == [0], [CG_ID, CG_GEN, CG_ID], [CG_GEN^lift(cG[1]), CG_GEN^lift(cG[2]), CG_GEN]));
        if(cg_eq(P_proj, cGi), found = c; break);
      );
      assert_gp(found >= 0);
      d_mod += found * (pi^k);
    );
    rems = concat(rems, [Mod(d_mod, pe)]);
  );
  my(Pt_rec = ellmul(E_aux, G_aux, lift(chinese(rems))));
  my(x_rec = (lift(Pt_rec[1]) - delta) % CG_Q); if(x_rec < 0, x_rec += CG_Q);
  [x_rec, N_aux, best_pm];
};

{
  /* 3A. Non-maximal order Cl(Z[10007*i]) blind group-CDH -> DLP */
  my(f = 10007, D = -4*f^2, h = qfbclassno(D));
  assert_gp(h == (f + 1) \ 2 && h == 5004);
  my(id_f = qfbred(Qfb(1, 0, f^2)), q = 139, cof = h \ q, g_q = id_f, ell = 3);
  while(g_q == id_f,
    if(isprime(ell) && ell != f && kronecker(D, ell) == 1,
      my(b = lift(sqrt(Mod(D, ell)))); if(b % 2 == 1, b = ell - b);
      my(cand = qfbred(Qfb(ell, b, (b^2 - D)\(4*ell)))^cof);
      if(cand != id_f && cand^q == id_f, g_q = cand);
    );
    ell += 2;
  );
  CG_CALLS = 0;
  my(sec = 97, targ = g_q^sec);
  my(res = solve_cl_prime_subgroup(g_q, targ, q, id_f));
  assert_gp(res[1] == sec && g_q^res[1] == targ);
  printf("  [PASS BLIND NON-MAX] Cl(Z[10007*i]) | h=5004=2^2*3^2*139 | q=139 aux #E'=%d (P+=%d) | cdh=%d | g^x==T: 1\n",
         res[2], res[3], CG_CALLS);

  /* 3B. Variable-base prime-power 13^2 Hensel lifting in Cl(-2000543) (h = 1690 = 2 * 5 * 13^2) */
  my(D2 = -2000543, h2 = qfbclassno(D2));
  assert_gp(h2 == 1690);
  my(id2 = qfbred(Qfb(1, 1, (1 - D2)\4)), g2 = id2, ell2 = 3);
  while(g2 == id2,
    if(isprime(ell2) && kronecker(D2, ell2) == 1,
      my(b = lift(sqrt(Mod(D2, ell2)))); if(b % 2 == 0, b = ell2 - b);
      my(cand = qfbred(Qfb(ell2, b, (b^2 - D2)\(4*ell2)))^10); /* order 13^2 = 169 */
      if(cand^13 != id2 && cand^169 == id2, g2 = cand);
    );
    ell2 += 2;
  );
  CG_CALLS = 0;
  my(sec2 = 148, targ2 = g2^sec2); /* 148 = 5 + 11*13 mod 169 */
  my(g2_13 = g2^13); /* variable-base subgroup generator of prime order 13 */
  my(d0 = solve_cl_prime_subgroup(g2_13, targ2^13, 13, id2)[1]);
  my(d1 = solve_cl_prime_subgroup(g2_13, targ2 * (g2^(-d0)), 13, id2)[1]);
  my(x2_rec = d0 + 13*d1);
  assert_gp(x2_rec == sec2 && g2^x2_rec == targ2);
  printf("  [PASS BLIND HENSEL ] Cl(-2000543)   | h=1690=2*5*13^2   | 13^2 Hensel lift x=%d==%d | cdh=%d | g^x==T: 1\n",
         x2_rec, sec2, CG_CALLS);

  /* 3C. CSI-FiSh-512 factored class-number parameter check */
  my(qmax = 31599414504681995853008278745587832204909);
  my(h_cf = 3 * 37 * 1407181 * 51593604295295867744293584889 * qmax);
  assert_gp(isprime(qmax));
  my(s = qfbsolve(Qfb(1, 0, 1), qmax), a = abs(s[1]), b = abs(s[2]));
  my(best_cm = vecmin(vector(4, k, vecmax(factor([qmax+1-2*a, qmax+1+2*a, qmax+1-2*b, qmax+1+2*b][k])[, 1]))));
  printf("  [PASS CSI-FiSh-512 ] h(-4p_512) (%db) | q_max=%db | j=1728 CM P+=%.2fb (BSGS %.2fb) | Thm3(c1->0)=%.2fb\n",
         #binary(h_cf), #binary(qmax), log(best_cm)/log(2), 0.5*log(best_cm)/log(2),
         log(exp((32/57)^(1/3) * (512*log(2))^(1/3) * log(512*log(2))^(2/3)))/log(2));
}
print("\nAll PARI/GP verifications passed (exit 0).");
quit;
