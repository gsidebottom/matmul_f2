#!/usr/bin/env python3
"""mk_m4f.py SRC DST: derives lineenum9m4f.cc (label caps up to 4: a fourth residual mask r4) from lineenum9vrf.cc by
exact, counted text replacements.  Every replacement must match the expected number of times, else nothing is written.

This script follows enum/mk_m4.py of Tejasvi Tomar's rank444-f2 archive (B334-search.zip, Apache License 2.0), which
derives his lineenum9m4.cc from his lineenum9vr.cc in the same way.  The first 39 entries of R are his replacements
(the counts are those of lineenum9vrf.cc, and two of his entries have no match there because lineenum9vrf.cc calls the
dual check through the macros CERT_OWN and CERT_SIB); the other 48 are for the parts that lineenum9vrf.cc adds: the
multiplicity masks MM of the vectorized passes, the weighted dual check certBw, the warm LP and the skip tests.

For an IP whose label caps are all <= 3, r4 stays empty, so the search, its node counts and its leaves must equal
those of lineenum9vrf (lp/bench/m4f_tests.sh checks this, and compares with his lineenum9m4 on IPs with a cap of 4).
"""
import sys
src, dst = sys.argv[1], sys.argv[2]
s = open(src).read()
R = [('struct Piece { int ix; std::vector<int> seq; M128 a,b,c; /* allowed,r2,r3 at the donation point (carry LP fixes) */ };',
  'struct Piece { int ix; std::vector<int> seq; M128 a,b,c,e; /* allowed,r2,r3,r4 at the donation point (carry LP fixes) */ };',
  1),
 ('static inline int topk64(u64 x1,u64 x2,u64 x3,int k){ // max p with popcount(x1>>p)+popcount(x2>>p)+popcount(x3>>p) >= k, or -1\n'
  '  if(__builtin_popcountll(x1)+__builtin_popcountll(x2)+__builtin_popcountll(x3)<k) return -1;\n'
  '  int lo=0,hi=63; while(lo<hi){ int mid=(lo+hi+1)>>1; if(__builtin_popcountll(x1>>mid)+__builtin_popcountll(x2>>mid)+__builtin_popcountll(x3>>mid)>=k) lo=mid; else hi=mid-1; } return lo; }',
  'static inline int topk64(u64 x1,u64 x2,u64 x3,u64 x4,int k){ // max p with popcount(x1>>p)+..+popcount(x4>>p) >= k, or -1\n'
  '  if(__builtin_popcountll(x1)+__builtin_popcountll(x2)+__builtin_popcountll(x3)+__builtin_popcountll(x4)<k) return -1;\n'
  '  int lo=0,hi=63; while(lo<hi){ int mid=(lo+hi+1)>>1; if(__builtin_popcountll(x1>>mid)+__builtin_popcountll(x2>>mid)+__builtin_popcountll(x3>>mid)+__builtin_popcountll(x4>>mid)>=k) lo=mid; else hi=mid-1; } return lo; }',
  1),
 ('static inline int topk(M128 B1,M128 B2,M128 B3,int k){ if(k<=0) return 255;', 'static inline int topk(M128 B1,M128 B2,M128 B3,M128 B4,int k){ if(k<=0) return 255;', 1),
 ('int c=__builtin_popcountll(B1.w[q])+__builtin_popcountll(B2.w[q])+__builtin_popcountll(B3.w[q]);', 'int c=__builtin_popcountll(B1.w[q])+__builtin_popcountll(B2.w[q])+__builtin_popcountll(B3.w[q])+__builtin_popcountll(B4.w[q]);', 1),
 ('if(c>=k) return 64*q+topk64(B1.w[q],B2.w[q],B3.w[q],k); k-=c; }', 'if(c>=k) return 64*q+topk64(B1.w[q],B2.w[q],B3.w[q],B4.w[q],k); k-=c; }', 1),
 ('M128 allowed,r2,r3; M128 stA[64],st2[64],st3[64];', 'M128 allowed,r2,r3,r4; M128 stA[64],st2[64],st3[64],st4[64];', 1),
 ('allowed=M128{}; r2=M128{}; r3=M128{};', 'allowed=M128{}; r2=M128{}; r3=M128{}; r4=M128{};', 1),
 ('if(ub[l]>=3) SET(r3,l); }', 'if(ub[l]>=3) SET(r3,l); if(ub[l]>=4) SET(r4,l); }', 1),
 ('long long certB(const std::vector<uint32_t>& rs,const std::vector<long long>& Y,M128 S1,M128 S2,M128 S3,int pos){', 'long long certB(const std::vector<uint32_t>& rs,const std::vector<long long>& Y,M128 S1,M128 S2,M128 S3,M128 S4,int pos){', 1),
 ('B+=(long long)(1+TST(S2,l)+TST(S3,l))*(SC-T[l]);', 'B+=(long long)(1+TST(S2,l)+TST(S3,l)+TST(S4,l))*(SC-T[l]);', 2),
 ('M128 S1=AND(allowed,suf[pos]), S2=AND(r2,suf[pos]), S3=AND(r3,suf[pos]);', 'M128 S1=AND(allowed,suf[pos]), S2=AND(r2,suf[pos]), S3=AND(r3,suf[pos]), S4=AND(r4,suf[pos]);', 2),
 ('int u=1+TST(S2,l)+TST(S3,l);', 'int u=1+TST(S2,l)+TST(S3,l)+TST(S4,l);', 1),
 ('if(km<=0){ CLR(allowed,l); CLR(r2,l); CLR(r3,l); } else if(km==1){ CLR(r2,l); CLR(r3,l); } else CLR(r3,l); } }',
  'if(km<=0){ CLR(allowed,l); CLR(r2,l); CLR(r3,l); CLR(r4,l); } else if(km==1){ CLR(r2,l); CLR(r3,l); CLR(r4,l); } else if(km==2){ CLR(r3,l); CLR(r4,l); } else CLR(r4,l); } }',
  1),
 ('int lpCustom(int pos,int rem,M128 S1,M128 S2,M128 S3,int nc,', 'int lpCustom(int pos,int rem,M128 S1,M128 S2,M128 S3,M128 S4,int nc,', 1),
 ('certB(dsup[d],dY[d],S1,S2,S3,pos)', 'certB(dsup[d],dY[d],S1,S2,S3,S4,pos)', 4),
 ('M128 sup2=M128{}, sup3=M128{};', 'M128 sup2=M128{}, sup3=M128{}, sup4=M128{};', 1),
 ('if(plX[j]>2+1e-9) SET(sup3,l); }', 'if(plX[j]>2+1e-9) SET(sup3,l); if(plX[j]>3+1e-9) SET(sup4,l); }', 1),
 ('const M128* mp_[]={&supp,&sup2,&sup3}; sepScan(xl,mp_,3,', 'const M128* mp_[]={&supp,&sup2,&sup3,&sup4}; sepScan(xl,mp_,4,', 2),
 ('if(PC(ms)+PC(AND(ms,sup2))+PC(AND(ms,sup3))<=b) continue;', 'if(PC(ms)+PC(AND(ms,sup2))+PC(AND(ms,sup3))+PC(AND(ms,sup4))<=b) continue;', 1),
 ('cuI[nc]=1+TST(S2,l)+TST(S3,l);', 'cuI[nc]=1+TST(S2,l)+TST(S3,l)+TST(S4,l);', 1),
 ('return bres(r) < PC(AND(m,S1))+PC(AND(m,S2))+PC(AND(m,S3)); };', 'return bres(r) < PC(AND(m,S1))+PC(AND(m,S2))+PC(AND(m,S3))+PC(AND(m,S4)); };', 2),
 ('int st=lpCustom(pos,rem,S1,S2,S3,nc,', 'int st=lpCustom(pos,rem,S1,S2,S3,S4,nc,', 2),
 ('inline void add(int l){ stA[d]=allowed; st2[d]=r2; st3[d]=r3;', 'inline void add(int l){ stA[d]=allowed; st2[d]=r2; st3[d]=r3; st4[d]=r4;', 1),
 ('if(res<=0) CLR(allowed,l); if(res<2) CLR(r2,l); if(res<3) CLR(r3,l);', 'if(res<=0) CLR(allowed,l); if(res<2) CLR(r2,l); if(res<3) CLR(r3,l); if(res<4) CLR(r4,l);', 1),
 ('r2=AND(r2,allowed); r3=AND(r3,allowed); }', 'r2=AND(r2,allowed); r3=AND(r3,allowed); r4=AND(r4,allowed); }', 1),
 ('allowed=stA[d]; r2=st2[d]; r3=st3[d]; }', 'allowed=stA[d]; r2=st2[d]; r3=st3[d]; r4=st4[d]; }', 1),
 ('return PC(A)+PC(AND(r2,suf[l]))+PC(AND(r3,suf[l])); }', 'return PC(A)+PC(AND(r2,suf[l]))+PC(AND(r3,suf[l]))+PC(AND(r4,suf[l])); }', 1),
 ('M128 A=AND(allowed,suf[l]), A2=AND(r2,suf[l]), A3=AND(r3,suf[l]);\n    int wa=PC(A)+PC(A2)+PC(A3);', 'M128 A=AND(allowed,suf[l]), A2=AND(r2,suf[l]), A3=AND(r3,suf[l]), A4=AND(r4,suf[l]);\n    int wa=PC(A)+PC(A2)+PC(A3)+PC(A4);', 1),
 ('if(PC(ANDN(A,m))+PC(ANDN(A2,m))+PC(ANDN(A3,m))<need){ postRow=r; return false; } }', 'if(PC(ANDN(A,m))+PC(ANDN(A2,m))+PC(ANDN(A3,m))+PC(ANDN(A4,m))<need){ postRow=r; return false; } }', 1),
 ('M128 A=AND(allowed,suf[pos]), A2=AND(r2,suf[pos]), A3=AND(r3,suf[pos]);\n    int lmax=topk(A,A2,A3,rem);', 'M128 A=AND(allowed,suf[pos]), A2=AND(r2,suf[pos]), A3=AND(r3,suf[pos]), A4=AND(r4,suf[pos]);\n    int lmax=topk(A,A2,A3,A4,rem);', 1),
 ('M128 L1=AND(A,suf[lmax]), L2=AND(A2,suf[lmax]), L3=AND(A3,suf[lmax]);', 'M128 L1=AND(A,suf[lmax]), L2=AND(A2,suf[lmax]), L3=AND(A3,suf[lmax]), L4=AND(A4,suf[lmax]);', 1),
 ('int w=PC(ANDN(L1,m))+PC(ANDN(L2,m))+PC(ANDN(L3,m)); if(w>=need) return false;', 'int w=PC(ANDN(L1,m))+PC(ANDN(L2,m))+PC(ANDN(L3,m))+PC(ANDN(L4,m)); if(w>=need) return false;', 1),
 ('lmax=topk(ANDN(A,m),ANDN(A2,m),ANDN(A3,m),need); prepRow=r; if(lmax>=pos){ L1=AND(A,suf[lmax]); L2=AND(A2,suf[lmax]); L3=AND(A3,suf[lmax]); }',
  'lmax=topk(ANDN(A,m),ANDN(A2,m),ANDN(A3,m),ANDN(A4,m),need); prepRow=r; if(lmax>=pos){ L1=AND(A,suf[lmax]); L2=AND(A2,suf[lmax]); L3=AND(A3,suf[lmax]); L4=AND(A4,suf[lmax]); }',
  1),
 ('int w=PC(ANDN(L1,m))+PC(ANDN(L2,m))+PC(ANDN(L3,m));\n', 'int w=PC(ANDN(L1,m))+PC(ANDN(L2,m))+PC(ANDN(L3,m))+PC(ANDN(L4,m));\n', 1),
 ('if(w<need){ lmax=topk(ANDN(A,m),ANDN(A2,m),ANDN(A3,m),need); prepRow=r; if(lmax<pos) return -1;', 'if(w<need){ lmax=topk(ANDN(A,m),ANDN(A2,m),ANDN(A3,m),ANDN(A4,m),need); prepRow=r; if(lmax<pos) return -1;', 1),
 ('L1=AND(A,suf[lmax]); L2=AND(A2,suf[lmax]); L3=AND(A3,suf[lmax]); w=PC(ANDN(L1,m))+PC(ANDN(L2,m))+PC(ANDN(L3,m));',
  'L1=AND(A,suf[lmax]); L2=AND(A2,suf[lmax]); L3=AND(A3,suf[lmax]); L4=AND(A4,suf[lmax]); w=PC(ANDN(L1,m))+PC(ANDN(L2,m))+PC(ANDN(L3,m))+PC(ANDN(L4,m));',
  2),
 ('PQ.push_back({curJob,std::vector<int>(seq,seq+d),allowed,r2,r3});', 'PQ.push_back({curJob,std::vector<int>(seq,seq+d),allowed,r2,r3,r4});', 1),
 ('if(ub[l]>3){ fprintf(stderr,"ub[%d]=%d > 3 unsupported\\n",l,ub[l]); return 2; }', 'if(ub[l]>4){ fprintf(stderr,"ub[%d]=%d > 4 unsupported\\n",l,ub[l]); return 2; }', 1),
 ('s.allowed=pc.a; s.r2=pc.b; s.r3=pc.c;', 's.allowed=pc.a; s.r2=pc.b; s.r3=pc.c; s.r4=pc.e;', 1),
 ('u64 MM[3]={0,0,0};', 'u64 MM[4]={0,0,0,0};', 1),
 ('if(mult[l]<=3) MM[mult[l]-1]|=1ULL<<l;', 'if(mult[l]<=4) MM[mult[l]-1]|=1ULL<<l;', 1),
 ('if(mult[l]<=3) MM[mult[l]-1]&=~(1ULL<<l);', 'if(mult[l]<=4) MM[mult[l]-1]&=~(1ULL<<l);', 1),
 ('  // PC(m & MM[0]) + PC(m & MM[1]) + PC(m & MM[2]) (= cnt[r], kept by add() for the other parts of the search)', '  // PC(m & MM[0]) + PC(m & MM[1]) + PC(m & MM[2]) + PC(m & MM[3]) (= cnt[r], kept by add() for the other parts of the search)', 1),
 ('  //   certB = sum_r Y_r (cap_r - count_r) + the sum of W over the labels of S1, of S2 and of S3 that are in Z\n  // (S2 and S3 are subsets of S1, so a label of S1 counts once for each unit of its upper bound, as in certB).',
  '  //   certB = sum_r Y_r (cap_r - count_r) + the sum of W over the labels of S1, of S2, of S3 and of S4 that are in Z\n  // (S2, S3 and S4 are subsets of S1, so a label of S1 counts once for each unit of its upper bound, as in certB).',
  1),
 ('inline long long certBw(const std::vector<uint32_t>& rs,const std::vector<long long>& Y,const DualW& w,M128 S1,M128 S2,M128 S3){',
  'inline long long certBw(const std::vector<uint32_t>& rs,const std::vector<long long>& Y,const DualW& w,M128 S1,M128 S2,M128 S3,M128 S4){',
  1),
 ('    m=S3.w[0]&w.Z; while(m){ int l=__builtin_ctzll(m); m&=m-1; B+=w.W[l]; }\n', '    m=S3.w[0]&w.Z; while(m){ int l=__builtin_ctzll(m); m&=m-1; B+=w.W[l]; }\n    m=S4.w[0]&w.Z; while(m){ int l=__builtin_ctzll(m); m&=m-1; B+=w.W[l]; }\n', 1),
 ('{ long long B0=certB(rs,Y,S1,S2,S3,0);', '{ long long B0=certB(rs,Y,S1,S2,S3,S4,0);', 1),
 ('#define CERT_OWN(dd,S1,S2,S3,pos) certBw(dsup[dd],dY[dd],ownW(dd),S1,S2,S3)', '#define CERT_OWN(dd,S1,S2,S3,S4,pos) certBw(dsup[dd],dY[dd],ownW(dd),S1,S2,S3,S4)', 1),
 ('#define CERT_SIB(dd,j,S1,S2,S3,pos) certBw(kS[dd][j],kY[dd][j],kWt[dd][j],S1,S2,S3)', '#define CERT_SIB(dd,j,S1,S2,S3,S4,pos) certBw(kS[dd][j],kY[dd][j],kWt[dd][j],S1,S2,S3,S4)', 1),
 ('#define CERT_SK(dd,j,S1,S2,S3,pos) certBw(skS[dd][j],skY[dd][j],skWt[dd][j],S1,S2,S3)', '#define CERT_SK(dd,j,S1,S2,S3,S4,pos) certBw(skS[dd][j],skY[dd][j],skWt[dd][j],S1,S2,S3,S4)', 1),
 ('#define CERT_OWN(dd,S1,S2,S3,pos) certB(dsup[dd],dY[dd],S1,S2,S3,pos)', '#define CERT_OWN(dd,S1,S2,S3,S4,pos) certB(dsup[dd],dY[dd],S1,S2,S3,S4,pos)', 1),
 ('#define CERT_SIB(dd,j,S1,S2,S3,pos) certB(kS[dd][j],kY[dd][j],S1,S2,S3,pos)', '#define CERT_SIB(dd,j,S1,S2,S3,S4,pos) certB(kS[dd][j],kY[dd][j],S1,S2,S3,S4,pos)', 1),
 ('#define CERT_SK(dd,j,S1,S2,S3,pos) certB(skS[dd][j],skY[dd][j],S1,S2,S3,pos)', '#define CERT_SK(dd,j,S1,S2,S3,S4,pos) certB(skS[dd][j],skY[dd][j],S1,S2,S3,S4,pos)', 1),
 ('  // when T_l < SC.  Upper bounds shrink allowed/r2/r3; a label forced to appear caps the next label at it.', '  // when T_l < SC.  Upper bounds shrink allowed/r2/r3/r4; a label forced to appear caps the next label at it.', 1),
 ('void warmChild(int pos,M128 S1,M128 S2,M128 S3){', 'void warmChild(int pos,M128 S1,M128 S2,M128 S3,M128 S4){', 1),
 ('? (double)(1+TST(S2,l)+TST(S3,l)) : 0.0; };', '? (double)(1+TST(S2,l)+TST(S3,l)+TST(S4,l)) : 0.0; };', 1),
 ('return (int)capv[r]-(int)cnt[r] < PC(AND(m,S1))+PC(AND(m,S2))+PC(AND(m,S3)); };', 'return (int)capv[r]-(int)cnt[r] < PC(AND(m,S1))+PC(AND(m,S2))+PC(AND(m,S3))+PC(AND(m,S4)); };', 1),
 ('int lpWarm(int pos,int rem,M128 S1,M128 S2,M128 S3,int& lreq,bool& fixed){', 'int lpWarm(int pos,int rem,M128 S1,M128 S2,M128 S3,M128 S4,int& lreq,bool& fixed){', 1),
 ('WarmLP& W=wslot[d]; warmChild(pos,S1,S2,S3); W.valid=false;', 'WarmLP& W=wslot[d]; warmChild(pos,S1,S2,S3,S4); W.valid=false;', 1),
 ('M128 supp=M128{}, sup2=M128{}, sup3=M128{};', 'M128 supp=M128{}, sup2=M128{}, sup3=M128{}, sup4=M128{};', 1),
 ('if(x>1+1e-9) SET(sup2,l); if(x>2+1e-9) SET(sup3,l); } else xl[l]=0; }', 'if(x>1+1e-9) SET(sup2,l); if(x>2+1e-9) SET(sup3,l); if(x>3+1e-9) SET(sup4,l); } else xl[l]=0; }', 1),
 ('M128 S1=AND(allowed,suf[p1]), S2=AND(r2,suf[p1]), S3=AND(r3,suf[p1]);', 'M128 S1=AND(allowed,suf[p1]), S2=AND(r2,suf[p1]), S3=AND(r3,suf[p1]), S4=AND(r4,suf[p1]);', 1),
 ('if(PC(S1)+PC(S2)+PC(S3)<rem){ tl.skW++; return true; }', 'if(PC(S1)+PC(S2)+PC(S3)+PC(S4)<rem){ tl.skW++; return true; }', 1),
 ('CERT_OWN(d,S1,S2,S3,p1)', 'CERT_OWN(d,S1,S2,S3,S4,p1)', 1),
 ('CERT_SK(d,j,S1,S2,S3,p1)', 'CERT_SK(d,j,S1,S2,S3,S4,p1)', 1),
 ('CERT_SIB(d,j,S1,S2,S3,p1)', 'CERT_SIB(d,j,S1,S2,S3,S4,p1)', 1),
 ('CERT_SIB(d+1,j,S1,S2,S3,p1)', 'CERT_SIB(d+1,j,S1,S2,S3,S4,p1)', 1),
 ('cu[nc]=1+TST(S2,l)+TST(S3,l); nc++; } }', 'cu[nc]=1+TST(S2,l)+TST(S3,l)+TST(S4,l); nc++; } }', 1),
 ('M128 sa=allowed, s2=r2, s3=r3;', 'M128 sa=allowed, s2=r2, s3=r3, s4=r4;', 1),
 ('int st=lpCustom(p1,rem,S1,S2,S3,nc,', 'int st=lpCustom(p1,rem,S1,S2,S3,S4,nc,', 1),
 ('allowed=sa; r2=s2; r3=s3;', 'allowed=sa; r2=s2; r3=s3; r4=s4;', 1),
 ('warmChild(pos,AND(allowed,suf[pos]),AND(r2,suf[pos]),AND(r3,suf[pos]));', 'warmChild(pos,AND(allowed,suf[pos]),AND(r2,suf[pos]),AND(r3,suf[pos]),AND(r4,suf[pos]));', 1),
 ('CERT_OWN(d-1,S1,S2,S3,pos)', 'CERT_OWN(d-1,S1,S2,S3,S4,pos)', 1),
 ('CERT_SIB(d,j,S1,S2,S3,pos)', 'CERT_SIB(d,j,S1,S2,S3,S4,pos)', 1),
 ('int st=lpWarm(pos,rem,S1,S2,S3,lreq,fixed);', 'int st=lpWarm(pos,rem,S1,S2,S3,S4,lreq,fixed);', 1),
 ('const u64 a1=A.w[0], a2=A2.w[0], a3=A3.w[0];', 'const u64 a1=A.w[0], a2=A2.w[0], a3=A3.w[0], a4=A4.w[0];', 1),
 ('if(__builtin_popcountll(a1&~m)+__builtin_popcountll(a2&~m)+__builtin_popcountll(a3&~m)<need){ postRow=r; return false; } } }',
  'if(__builtin_popcountll(a1&~m)+__builtin_popcountll(a2&~m)+__builtin_popcountll(a3&~m)+__builtin_popcountll(a4&~m)<need){ postRow=r; return false; } } }',
  1),
 ('const u64 m1=MM[0], m2=MM[1], m3=MM[2];', 'const u64 m1=MM[0], m2=MM[1], m3=MM[2], m4=MM[3];', 1),
 ('wq[k]=(uint8_t)(__builtin_popcountll(a1&~m)+__builtin_popcountll(a2&~m)+__builtin_popcountll(a3&~m));',
  'wq[k]=(uint8_t)(__builtin_popcountll(a1&~m)+__builtin_popcountll(a2&~m)+__builtin_popcountll(a3&~m)+__builtin_popcountll(a4&~m));',
  1),
 ('nb[i]=(int16_t)(rem-(int)cpp[i]+__builtin_popcountll(m&m1)+__builtin_popcountll(m&m2)+__builtin_popcountll(m&m3)); }',
  'nb[i]=(int16_t)(rem-(int)cpp[i]+__builtin_popcountll(m&m1)+__builtin_popcountll(m&m2)+__builtin_popcountll(m&m3)+__builtin_popcountll(m&m4)); }',
  1),
 ('    // lineenum9vrf: the weights w of all rows for the current L1..L3 in one pass that the compiler vectorizes; when a row\n    // binds, L1..L3 shrink and the weights of the rows after it are computed again (his loop uses the new L1..L3 there)',
  '    // lineenum9vrf: the weights w of all rows for the current L1..L4 in one pass that the compiler vectorizes; when a row\n    // binds, L1..L4 shrink and the weights of the rows after it are computed again (his loop uses the new L1..L4 there)',
  1),
 ('const u64 l1=L1.w[0], l2=L2.w[0], l3=L3.w[0];', 'const u64 l1=L1.w[0], l2=L2.w[0], l3=L3.w[0], l4=L4.w[0];', 1),
 ('wb[i]=(uint8_t)(__builtin_popcountll(l1&~m)+__builtin_popcountll(l2&~m)+__builtin_popcountll(l3&~m)); } };',
  'wb[i]=(uint8_t)(__builtin_popcountll(l1&~m)+__builtin_popcountll(l2&~m)+__builtin_popcountll(l3&~m)+__builtin_popcountll(l4&~m)); } };',
  1),
 ('if(w<need){ const M128& m=rows[r].mask; lmax=topk(ANDN(A,m),ANDN(A2,m),ANDN(A3,m),need); prepRow=r; if(lmax<pos) return -1;',
  'if(w<need){ const M128& m=rows[r].mask; lmax=topk(ANDN(A,m),ANDN(A2,m),ANDN(A3,m),ANDN(A4,m),need); prepRow=r; if(lmax<pos) return -1;',
  1),
 ('M128 S1=AND(allowed,suf[l+1]), S2=AND(r2,suf[l+1]), S3=AND(r3,suf[l+1]);', 'M128 S1=AND(allowed,suf[l+1]), S2=AND(r2,suf[l+1]), S3=AND(r3,suf[l+1]), S4=AND(r4,suf[l+1]);', 1),
 ('certBw(*lkS[d+1],*lkY[d+1],lw,S1,S2,S3);', 'certBw(*lkS[d+1],*lkY[d+1],lw,S1,S2,S3,S4);', 1),
 ('certB(*lkS[d+1],*lkY[d+1],S1,S2,S3,l+1);', 'certB(*lkS[d+1],*lkY[d+1],S1,S2,S3,S4,l+1);', 1)]
bad = []
for old, new, k in R:
    c = s.count(old)
    if c != k:
        bad.append((c, k, old[:90]))
    s = s.replace(old, new)
if bad:
    for b in bad:
        print("MISMATCH", b)
    sys.exit(1)
s = "// lineenum9m4f.cc: lineenum9vrf.cc with label caps up to 4 (a fourth residual mask r4); derived by mk_m4f.py, do not edit.\n" + s
open(dst, "w").write(s)
T3 = ("S3", "r3", "A3", "L3", "sup3", "MM[2]", "m3", "l3", "a3", "st3", "s3")
T4 = ("S4", "r4", "A4", "L4", "sup4", "MM[3]", "m4", "l4", "a4", "st4", "s4")
# (the code between the marks "(NW > 1: begin)" and "(NW > 1: end)" is for IPs of more than one word, which this
# program is never built for: its lines keep their three masks)
left = []; wide = False
for ln in s.split("\n"):
    if "(NW > 1: begin)" in ln: wide = True
    if not wide and any(t in ln for t in T3) and not any(t in ln for t in T4): left.append(ln)
    if "(NW > 1: end)" in ln: wide = False
print(f"wrote {dst}: {len(R)} replacement kinds; lines with a 3-mask and no 4-mask: {len(left)}")
for ln in left:
    print("  CHECK:", ln.strip()[:160])
