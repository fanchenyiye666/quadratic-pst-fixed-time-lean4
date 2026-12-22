"""Read public metadata, retaining only dates, titles, identifiers and query status."""
import concurrent.futures, requests, datetime, re, json
from urllib.parse import quote
queries = {
    'Crossref': ('https://api.crossref.org/works',{'query.title':'perfect state transfer','filter':'from-pub-date:2026-12-01,until-pub-date:2026-12-23','rows':'75','select':'title,DOI,issued'}),
    'OpenAlex': ('https://api.openalex.org/works', {'filter':'title.search:perfect state transfer,from_publication_date:2026-12-01,to_publication_date:2026-12-23','per_page':'100','select':'display_name,publication_date,doi'}),
    'DataCite':('https://api.datacite.org/dois', {'query':'titles.title:"perfect state transfer" AND publicationYear:2026','page[size]':100}),
    'Zenodo':('https://zenodo.org/api/records', {'q':'metadata.title:"perfect state transfer"','size':30,'sort':'mostrecent'}),
    'Liu':('https://zenodo.org/api/records/24995075',{}),
    'Liu_DOI':('https://api.datacite.org/dois/10.5281/zenodo.24995075',{}),
    'arXiv':('https://export.arxiv.org/api/query',{'search_query':'all:"perfect state transfer" AND submittedDate:[202612010000 TO 202612222359]','max_results':100,'sortBy':'submittedDate','sortOrder':'descending'}),
}
def fetch(item):
    key,(url,params)=item
    out=dict(source=key,request=requests.Request("GET",url,params=params).prepare().url)
    try:
        r=requests.get(url,params=params,timeout=18)
        out['status']=r.status_code
        r.raise_for_status()
        if key=='arXiv':
            from xml.etree import ElementTree as ET
            out['records']=[(p.findtext('{*}title'),p.findtext('{*}id')) for p in ET.fromstring(r.content).findall('{*}entry')]
        else:
            body=r.json()
            if key=='Crossref': out['records']=body['message']['items']
            elif key=='OpenAlex': out['records']=body['results']
            elif key in ('DataCite','Liu_DOI'):
                data=body["data"] if key=='DataCite' else [body['data']]
                out['records']=[(x['id'],x["attributes"]["titles"],x["attributes"]["created"]) for x in data]
            else:
                data=body['hits']['hits'] if key=='Zenodo' else [body]
                out['records']=[(a['metadata']['title'],a.get('doi'),a['metadata'].get('publication_date')) for a in data]
    except Exception as e:
        out["failure"]=type(e).__name__
    return out
print(json.dumps({'access_time':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'queries':list(concurrent.futures.ThreadPoolExecutor(5).map(fetch,queries.items()))},ensure_ascii=False,indent=2))
